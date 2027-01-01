/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
public import TauCeti.LinearAlgebra.Determinant.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The line of invariant top-degree forms of an affine group

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of the affine group
`G = Spec H`, with cotangent space at the identity `ω = 𝔪 ⧸ 𝔪 ^ 2`, `𝔪 = ker ε`
(`TauCeti.Bialgebra.CotangentSpace`), assumed finite free (for instance finite-dimensional over a
field). The left-invariant differentials of `G` are the elements of `ω`
(`TauCeti.HopfAlgebra.kaehlerDifferentialEquivTensorCotangentSpace`), so the left-invariant
top-degree differential forms are the top exterior power

`ω_G = ⋀ᵈ ω`, `d = dim ω`

(`TauCeti.Bialgebra.TopFormLine`), the determinant line of `ω`. Over a field, a *gauge form* is a
nonzero element of it; gauge forms define the Haar measures `|ω|_v` on the groups of local points,
and these local measures are the inputs from which the Tamagawa measure is built, after inserting
convergence factors in their product over all places and normalizing globally.

The construction `TauCeti.Bialgebra.TopFormLine` is stated for a commutative bialgebra, where it
is just the determinant line of the cotangent space at the identity of the affine monoid; its
interpretation as the line of left-invariant top forms holds only for Hopf algebras. It is only
defined when the cotangent space is finite free (for instance the infinite torus, whose cotangent
space is infinite-dimensional, has no top-form line), so that the top degree `d` exists: for a
finite module that is not free, `⋀^finrank` need not be the top exterior power.

This file proves the three basic properties of this line, for a finite free cotangent space:

* it has rank one (`TauCeti.Bialgebra.finrank_topFormLine`), so over a field a gauge form is
  unique up to a nonzero scalar;
* its formation commutes with every extension of scalars `R → S` between nontrivial commutative
  rings (more generally, rings with the strong rank condition) through the canonical map
  `c ⊗ (dh₁ ∧ ⋯ ∧ dh_d) ↦ c • (d(1 ⊗ h₁) ∧ ⋯ ∧ d(1 ⊗ h_d))`, where `dh` is the class of
  `h - ε h` in `ω` (`TauCeti.Bialgebra.topFormLineBaseChangeEquiv` and
  `TauCeti.Bialgebra.coe_topFormLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti`); this is the base
  change of determinant lines `LinearEquiv.detLineBaseChange` along the base change of cotangent
  spaces, so on generators `v₁ ∧ ⋯ ∧ v_d` it is `LinearEquiv.detLineBaseChange_tmul_ιMulti`, and in
  rank zero it sends the empty wedge to `1`
  (`LinearEquiv.detLineEquivOfFinrankEqZero_detLineBaseChange_tmul`);
* a rational point `g` acts on it, through the inner automorphism `x ↦ g x g⁻¹`, by the
  determinant of the adjoint representation `Ad g` on the Lie algebra
  (`TauCeti.HopfAlgebra.detLineCongr_cotangentSpaceEquiv_pointConjugationBialgEquiv_apply`).
  Classically, right translation by `g` sends a left-invariant form to the left-invariant form
  whose value at the identity is the pullback along the inner automorphism `x ↦ g⁻¹ x g`; over a
  field that pullback is multiplication by `det (Ad g)⁻¹`
  (`TauCeti.HopfAlgebra.detLineCongr_cotangentSpaceEquiv_pointConjugationBialgEquiv_inv_apply`),
  which gives the formula `R_g^* ω = det (Ad g)⁻¹ ω`. The comparison of right translation of
  Kähler differentials with this action at the identity is not formalized here.

Every element of the line is `c • dt₁ ∧ ⋯ ∧ dt_d` for functions `t₁, …, t_d` whose differentials
are a basis of `ω` (`TauCeti.Bialgebra.exists_eq_smul_ιMulti_cotangentMap`).

For a group of finite type over a field the cotangent space is finite-dimensional
(`TauCeti.Bialgebra.instModuleFiniteCotangentSpace`), so `d` is the dimension of the group when it
is smooth.

## References

* Z. Rosengarten, *Tamagawa numbers and other invariants of pseudo-reductive groups over global
  function fields*, arXiv:1806.10723v3, §1.1, pp. 2–3.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

namespace Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [_root_.Bialgebra R A]

/-- The top-form line `ω_G = ⋀ᵈ (𝔪 ⧸ 𝔪 ^ 2)` of the affine monoid `Spec A`, for a cotangent
space at the identity that is finite free, for instance finite-dimensional over a field: the
determinant line (`TauCeti.detLine`) of the cotangent space at the identity, of degree
`d = finrank R (𝔪 ⧸ 𝔪 ^ 2)`. For a bialgebra this is only the determinant of the identity
cotangent space. For a Hopf algebra it is the space of left-invariant top-degree differential forms
of the affine group `Spec A`, and over a field its nonzero elements are the gauge forms. The
finite freeness hypotheses are not used by the construction; they record that the top-form line is
only defined when the top degree exists. -/
abbrev TopFormLine [_hfree : Module.Free R (CotangentSpace R A)]
    [_hfin : Module.Finite R (CotangentSpace R A)] : Type _ :=
  detLine R (CotangentSpace R A)

variable [Module.Free R (CotangentSpace R A)] [Module.Finite R (CotangentSpace R A)]

/-- **The top-form line has rank one**: when the cotangent space at the identity is finite free,
for instance finite-dimensional over a field, `ω_G` has rank one. -/
theorem finrank_topFormLine : finrank R (TopFormLine R A) = 1 := by
  cases subsingleton_or_nontrivial R
  · exact Module.finrank_subsingleton
  · exact finrank_detLine R _

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

variable [StrongRankCondition R] [StrongRankCondition S]

/-- **The top-form line commutes with extension of scalars**: when the cotangent space at the
identity is finite free, for instance finite-dimensional over a field, and `S` is a commutative
`R`-algebra, with `R` and `S` nontrivial (more generally, satisfying the strong rank condition),
the isomorphism `S ⊗[R] ω_{Spec A} ≃ ω_{Spec (S ⊗[R] A)}` sending
`c ⊗ (dh₁ ∧ ⋯ ∧ dh_d)` to `c • (d(1 ⊗ h₁) ∧ ⋯ ∧ d(1 ⊗ h_d))`, where `dh` is the class of
`h - ε h` (`TauCeti.Bialgebra.coe_topFormLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti`). It is the
base change of determinant lines `LinearEquiv.detLineBaseChange` along the base change of
cotangent spaces `TauCeti.Bialgebra.cotangentSpaceBaseChangeEquiv`, so its value on generators
`c ⊗ (v₁ ∧ ⋯ ∧ v_d)` is `LinearEquiv.detLineBaseChange_tmul_ιMulti` and its value in rank zero is
`LinearEquiv.detLineEquivOfFinrankEqZero_detLineBaseChange_tmul`. -/
abbrev topFormLineBaseChangeEquiv : S ⊗[R] TopFormLine R A ≃ₗ[S] TopFormLine S (S ⊗[R] A) :=
  (cotangentSpaceBaseChangeEquiv R S A).detLineBaseChange

variable {R A S}

/-- `TauCeti.Bialgebra.topFormLineBaseChangeEquiv` sends `c ⊗ (dh₁ ∧ ⋯ ∧ dh_n)` to
`c • (d(1 ⊗ h₁) ∧ ⋯ ∧ d(1 ⊗ h_n))`, for an element of the top-form line given in the exterior
algebra as the exterior product of the differentials `dhᵢ`, the classes of `hᵢ - ε hᵢ`, indexed by
any `Fin n`. -/
theorem coe_topFormLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti (c : S) {x : TopFormLine R A}
    {n : ℕ} {h : Fin n → A}
    (hx : (x : ExteriorAlgebra R (CotangentSpace R A)) =
      ExteriorAlgebra.ιMulti R n (cotangentMap R A ∘ h)) :
    (topFormLineBaseChangeEquiv R A S (c ⊗ₜ x) :
        ExteriorAlgebra S (CotangentSpace S (S ⊗[R] A))) =
      c • ExteriorAlgebra.ιMulti S n fun i => cotangentMap S (S ⊗[R] A) ((1 : S) ⊗ₜ[R] h i) := by
  rw [LinearEquiv.coe_detLineBaseChange_tmul_of_coe_eq_ιMulti _ c hx]
  congr 2
  funext i
  simpa only [Function.comp_apply, one_smul] using
    cotangentSpaceBaseChangeEquiv_tmul_cotangentMap R S A (1 : S) (h i)

end BaseChange

section Coordinates

variable {R A : Type*} [CommRing R] [CommRing A] [_root_.Bialgebra R A]
  [Module.Free R (CotangentSpace R A)] [Module.Finite R (CotangentSpace R A)]

/-- **Top forms in coordinates.** Every element of the top-form line is a multiple
`c • dt₁ ∧ ⋯ ∧ dt_d` of the exterior product of the differentials of `t₁, …, t_d ∈ A` that are a
basis of the cotangent space at the identity. -/
theorem exists_eq_smul_ιMulti_cotangentMap [StrongRankCondition R] (η : TopFormLine R A) :
    ∃ (t : Fin (finrank R (CotangentSpace R A)) → A) (c : R),
      LinearIndependent R (cotangentMap R A ∘ t) ∧
        Submodule.span R (Set.range (cotangentMap R A ∘ t)) = ⊤ ∧
          η = c • exteriorPower.ιMulti R _ (cotangentMap R A ∘ t) := by
  let b := Module.finBasis R (CotangentSpace R A)
  choose t ht using fun i ↦ cotangentMap_surjective R A (b i)
  obtain ⟨c, hc⟩ := b.exists_smul_ιMulti_eq η
  have htb : cotangentMap R A ∘ t = b := funext ht
  exact ⟨t, c, htb ▸ b.linearIndependent, htb ▸ b.span_eq, htb ▸ hc.symm⟩

/-- The equation `η = c • v₁ ∧ ⋯ ∧ v_d` in the top-form line can be checked in the exterior algebra
of the cotangent space. -/
theorem coe_eq_smul_ιMulti_iff {η : TopFormLine R A} {c : R}
    {v : Fin (finrank R (CotangentSpace R A)) → CotangentSpace R A} :
    (η : ExteriorAlgebra R (CotangentSpace R A)) = c • ExteriorAlgebra.ιMulti R _ v ↔
      η = c • exteriorPower.ιMulti R _ v := by
  rw [← exteriorPower.ιMulti_apply_coe, ← Submodule.coe_smul, Subtype.coe_inj]

end Coordinates

end Bialgebra

namespace HopfAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- **A rational point acts on invariant top forms by the determinant of its adjoint action.**
The inner automorphism `x ↦ g x g⁻¹` of the affine group `Spec H` given by a rational point `g`
(`TauCeti.HopfAlgebra.pointConjugationBialgEquiv`) acts on the line of invariant top forms
`TauCeti.Bialgebra.TopFormLine R H` by multiplication by `det (Ad g)`, where `Ad g` is the adjoint
action of `g` on the Lie algebra of tangent vectors at the identity
(`Derivation.adRepresentation`). The cotangent space at the identity is assumed finite free, for
instance finite-dimensional over a field. -/
theorem detLineCongr_cotangentSpaceEquiv_pointConjugationBialgEquiv_apply
    [Module.Free R (Bialgebra.CotangentSpace R H)] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    (g : WithConv (H →ₐ[R] R)) (x : Bialgebra.TopFormLine R H) :
    (pointConjugationBialgEquiv g).cotangentSpaceEquiv.detLineCongr x =
      LinearMap.det (Derivation.adRepresentation R
        (AlgHom.mapValue (H := H) (Algebra.ofId R (Bialgebra.CounitAlgebra R H R)) g)) • x := by
  set φ := (pointConjugationBialgEquiv g).toBialgHom
  set e := Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)
  -- Under cotangent duality, the transpose of the cotangent map of `φ` is precomposition of
  -- tangent vectors with `φ`, which is the adjoint action of `g`.
  have hconj : (e : Dual R (Bialgebra.CotangentSpace R H) →ₗ[R] _) ∘ₗ
      Derivation.dualCotangentMap φ ∘ₗ (e.symm : _ →ₗ[R] Dual R (Bialgebra.CotangentSpace R H)) =
      Derivation.adRepresentation R
        (AlgHom.mapValue (H := H) (Algebra.ofId R (Bialgebra.CounitAlgebra R H R)) g) := by
    refine LinearMap.ext fun d ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap,
      Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply,
      derivationComp_pointConjugationBialgEquiv, Derivation.adRepresentation_apply]
  rw [LinearEquiv.detLineCongr_apply_eq_det_smul, BialgEquiv.coe_cotangentSpaceEquiv, ← hconj,
    LinearMap.det_conj, Derivation.dualCotangentMap_eq_dualMap, LinearMap.det_dualMap]

/-- **Right translation of invariant top forms**: over a field, the inner automorphism
`x ↦ g⁻¹ x g` given by a rational point `g` acts on the line of invariant top forms by
multiplication by `det (Ad g)⁻¹`. Classically, right translation by `g` sends a left-invariant
form to the left-invariant form whose value at the identity is the pullback of the original one
along this inner automorphism, so this gives the formula `R_g^* ω = det (Ad g)⁻¹ ω` for
left-invariant top forms `ω`. -/
theorem detLineCongr_cotangentSpaceEquiv_pointConjugationBialgEquiv_inv_apply {k : Type*} [Field k]
    [_root_.HopfAlgebra k H] [FiniteDimensional k (Bialgebra.CotangentSpace k H)]
    (g : WithConv (H →ₐ[k] k)) (x : Bialgebra.TopFormLine k H) :
    (pointConjugationBialgEquiv g⁻¹).cotangentSpaceEquiv.detLineCongr x =
      (LinearMap.det (Derivation.adRepresentation k
        (AlgHom.mapValue (H := H) (Algebra.ofId k (Bialgebra.CounitAlgebra k H k)) g)))⁻¹ • x := by
  rw [detLineCongr_cotangentSpaceEquiv_pointConjugationBialgEquiv_apply, map_inv]
  exact congrArg (· • x)
    (map_inv (LinearMap.det.comp (Derivation.adRepresentation k (R := k) (A := H))) _)

end HopfAlgebra

end TauCeti
