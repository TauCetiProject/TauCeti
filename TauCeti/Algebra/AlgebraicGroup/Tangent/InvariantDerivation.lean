/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.AlgebraicGroup.Representation.ComoduleAlgebra
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.LocallyNilpotent
import TauCeti.RingTheory.Derivation.Nilpotent

/-!
# Invariant derivations and nilpotent functions

Let `H` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid. A tangent
vector at the identity is a counit-valued derivation `d`. It extends to the derivation

```text
D h = ∑ h₍₁₎ d(h₍₂₎)
```

of the whole coordinate ring: the left-invariant vector field with value `d` at the identity.
As a linear map it is the action of `d` in the differentiated regular representation
(`TauCeti.Comodule.differential`); the point here is that this action satisfies the Leibniz
rule. It satisfies `ε ∘ D = d` and the invariance identity `Δ ∘ D = (id ⊗ D) ∘ Δ`. More generally,
on any right `H`-comodule `M`, the differentiated action `ρ'(d)` intertwines the coaction with
`id ⊗ D`, so local nilpotence of `D` passes to `ρ'(d)` on every comodule and, when `H` is
projective over `R`, can be detected on finite subcomodules of `H`.

Over a domain of characteristic zero, every derivation of `H` sends nilpotent functions into the
prime ideal `ker ε`. Applied to the invariant extension of `d`, this shows that every tangent
vector at the identity vanishes on the nilradical. Over a field of characteristic zero it
follows that the nilradical lies in the square of the augmentation ideal: nilpotent functions
vanish to second order at the identity, so the closed subscheme they cut out has the same
tangent space as the ambient group. This is the infinitesimal input to Cartier's theorem.

## Main declarations

* `TauCeti.Bialgebra.leftInvariantDerivation`: the left-invariant derivation extending a tangent
  vector at the identity.
* `TauCeti.Bialgebra.semiconj_subtypeVal_differential_leftInvariantDerivation`: on a subcomodule of
  `H` it is the differentiated action of the tangent vector.
* `TauCeti.Bialgebra.counit_leftInvariantDerivation`: its value at the identity is the tangent
  vector.
* `TauCeti.Bialgebra.comul_leftInvariantDerivation`: its invariance under left translations.
* `TauCeti.Bialgebra.comul_iterate_leftInvariantDerivation`: the same invariance for its
  iterates.
* `TauCeti.Bialgebra.iterate_leftInvariantDerivation_apply`: `Dⁿ h = ∑ h₍₁₎ ε(Dⁿ h₍₂₎)`.
* `TauCeti.Bialgebra.toConv_counit_comp_pow_leftInvariantDerivation`: `ε ∘ Dⁿ` is the `n`-th
  convolution power of `d`.
* `TauCeti.Bialgebra.eq_leftInvariantDerivation`: a left-invariant derivation is determined
  by its value at the identity.
* `BialgHom.map_leftInvariantDerivation`: invariant derivations intertwine a
  bialgebra morphism and its tangent map. The same holds for their iterates.
* `BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero`: the differential of a
  homomorphism preserves local nilpotence; it reflects it along surjective coordinate maps.
* `BialgEquiv.exists_iterate_leftInvariantDerivation_eq_zero_iff`: local nilpotence
  is invariant under a bialgebra isomorphism.
* `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_smul_eq_zero`,
  `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_nsmul_eq_zero` and
  `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_neg_eq_zero`: scaling and negation
  preserve local nilpotence of `leftInvariantDerivation`.
* `TauCeti.Bialgebra.iterate_two_leftInvariantDerivation_smul_eq_zero`: the left-invariant
  derivation of a square-zero multiple of a tangent vector has square zero.
* `TauCeti.Bialgebra.leftInvariantDerivation_injective`: a tangent vector is determined by its
  left-invariant derivation.
* `TauCeti.Bialgebra.commute_leftInvariantDerivation_iff`: two tangent vectors commute exactly
  when their left-invariant derivations commute.
* `TauCeti.Bialgebra.commute_leftInvariantDerivation_smul`: rescaling two tangent vectors keeps
  their left-invariant derivations commuting.
* `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_add_eq_zero`: the sum of two commuting
  tangent vectors with locally nilpotent left-invariant derivations has a locally nilpotent
  left-invariant derivation.
* `TauCeti.Bialgebra.eventually_leftInvariantDerivation_ad_pow_eq_zero`: if the left-invariant
  derivation of `d` is locally nilpotent, those of `(ad d) ^ m e` vanish on a given function for
  large `m`.
* `Derivation.isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_eq_zero`: if the
  cotangent space at the identity is finite, a tangent vector with locally nilpotent left-invariant
  derivation is `ad`-nilpotent.
* `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_forall_subcomodule` and
  `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isNilpotent`: when `H`
  is projective over `R`, (local) nilpotence on finite subcomodules of `H` implies local nilpotence
  of `leftInvariantDerivation d`.
* `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_convolutionAction`: if the
  functionals vanishing at `1` act locally nilpotently on the regular representation, every
  left-invariant derivation is locally nilpotent.
* `Derivation.apply_eq_zero_of_isNilpotent`: in characteristic zero, tangent vectors at the
  identity vanish on nilpotent functions.
* `TauCeti.Bialgebra.nilradical_le_augmentationIdeal_sq`: over a field of characteristic zero,
  the nilradical lies in the square of the augmentation ideal.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 3 (Cartier's theorem) and Chapter 10.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapters 11 and 12.
-/

public section

open TensorProduct LinearMap

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

/-- **The left-invariant derivation extending a tangent vector at the identity**:
`h ↦ ∑ h₍₁₎ d(h₍₂₎)`. This Lie algebra homomorphism is the differentiated regular
representation with its values regarded as derivations. -/
noncomputable def leftInvariantDerivation :
    Derivation R H (CounitAlgebra R H R) →ₗ⁅R⁆ Derivation R H H where
  toFun d := ComoduleAlgebra.differentialDerivation (R := R) (H := H) (A := H) d
  map_add' d e := by
    ext h
    simp only [ComoduleAlgebra.differentialDerivation_apply, add_apply, map_add,
      LinearMap.add_apply]
  map_smul' r d := by
    ext h
    simp only [ComoduleAlgebra.differentialDerivation_apply, smul_apply]
    exact LinearMap.congr_fun (map_smul (Comodule.differential (M := H)) r d) h
  map_lie' {d e} := by
    ext h
    simp only [ComoduleAlgebra.differentialDerivation_apply, Derivation.commutator_apply,
      LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]

/-- The left-invariant derivation is the differentiated regular representation. -/
theorem toLinearMap_leftInvariantDerivation (d : Derivation R H (CounitAlgebra R H R)) :
    (leftInvariantDerivation d).toLinearMap = Comodule.differential (R := R) (H := H) (M := H) d :=
  ComoduleAlgebra.differentialDerivation_toLinearMap (R := R) (H := H) (A := H) d

/-- The inclusion of a subcomodule of the regular comodule intertwines the differentiated action of
a tangent vector with its left-invariant derivation. -/
theorem semiconj_subtypeVal_differential_leftInvariantDerivation [Module.Flat R H]
    (N : Subcomodule R H H) (d : Derivation R H (CounitAlgebra R H R)) :
    Function.Semiconj (Subtype.val : N → H)
      (Comodule.differential (R := R) (H := H) (M := N) d) (leftInvariantDerivation d) := by
  intro x
  have hsub := (Subcomodule.subtype N).map_differential d x
  simpa only [Subcomodule.subtype_apply, ← toLinearMap_leftInvariantDerivation,
    Derivation.coeFn_coe] using hsub

/-- Scalar multiplication commutes with taking the left-invariant derivation. -/
@[simp]
theorem leftInvariantDerivation_smul (t : R) (d : Derivation R H (CounitAlgebra R H R)) :
    leftInvariantDerivation (t • d) = t • leftInvariantDerivation d :=
  (leftInvariantDerivation (R := R) (H := H)).toLinearMap.map_smul t d

/-- The left-invariant derivation contracts the comultiplication against the tangent vector. -/
theorem leftInvariantDerivation_apply (d : Derivation R H (CounitAlgebra R H R)) (h : H) :
    leftInvariantDerivation d h =
      tensorComponent ((CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap)
        (Coalgebra.comul (R := R) h) := by
  rw [← Derivation.coeFn_coe, toLinearMap_leftInvariantDerivation, Comodule.differential_apply,
    Comodule.instSelf_coact]

/-- **The left-invariant derivation has value `d` at the identity**: `ε ∘ D = d`. -/
@[simp]
theorem counit_leftInvariantDerivation (d : Derivation R H (CounitAlgebra R H R)) (h : H) :
    Coalgebra.counit (R := R) (leftInvariantDerivation d h) =
      CounitAlgebra.algEquivSelf R H R (d h) := by
  have h' := LinearMap.congr_fun
    (LinearMap.comp_tensorComponent (Coalgebra.counit (R := R) (A := H))
      ((CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap))
    (Coalgebra.comul (R := R) (A := H) h)
  rw [LinearMap.comp_apply, ← leftInvariantDerivation_apply] at h'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.rTensor_counit_comul,
    TensorProduct.lid_tmul, one_smul, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe] at h'
  exact h'

/-- **The left-invariant derivation commutes with left translations**:
`Δ ∘ D = (id ⊗ D) ∘ Δ`. -/
@[simp]
theorem comul_leftInvariantDerivation (d : Derivation R H (CounitAlgebra R H R)) (h : H) :
    Coalgebra.comul (R := R) (leftInvariantDerivation d h) =
      (leftInvariantDerivation d).toLinearMap.lTensor H (Coalgebra.comul (R := R) h) := by
  set φ := (CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap
  have hD : (leftInvariantDerivation d).toLinearMap = tensorComponent φ ∘ₗ Coalgebra.comul :=
    LinearMap.ext (leftInvariantDerivation_apply d)
  rw [leftInvariantDerivation_apply, hD, LinearMap.lTensor_comp, LinearMap.comp_apply,
    ← LinearMap.tensorComponent_assoc_symm,
    Coalgebra.coassoc_symm_apply, tensorComponent_rTensor]

/-- **Iterated invariant derivations commute with left translations**:
`Δ ∘ Dⁿ = (id ⊗ Dⁿ) ∘ Δ`. -/
theorem comul_iterate_leftInvariantDerivation (d : Derivation R H (CounitAlgebra R H R)) (n : ℕ)
    (h : H) :
    Coalgebra.comul (R := R) ((leftInvariantDerivation d)^[n] h) =
      ((leftInvariantDerivation d).toLinearMap ^ n).lTensor H (Coalgebra.comul (R := R) h) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [Function.iterate_succ_apply', comul_leftInvariantDerivation, ih, pow_succ',
      LinearMap.lTensor_mul, mul_apply_eq_comp]

/-- **Iterated invariant vector fields.** Applying `n` times the left-invariant derivation of a
tangent vector contracts the comultiplication against `ε ∘ Dⁿ`: `Dⁿ h = ∑ h₍₁₎ ε(Dⁿ h₍₂₎)`. -/
theorem iterate_leftInvariantDerivation_apply (d : Derivation R H (CounitAlgebra R H R))
    (n : ℕ) (h : H) :
    (leftInvariantDerivation d)^[n] h =
      tensorComponent (Coalgebra.counit (R := R) ∘ₗ (leftInvariantDerivation d).toLinearMap ^ n)
        (Coalgebra.comul (R := R) h) := by
  -- The counit axiom recovers `Dⁿ h` from its comultiplication.
  have hcounit := congrArg (TensorProduct.rid R H)
    (Coalgebra.lTensor_counit_comul (R := R) ((leftInvariantDerivation d)^[n] h))
  rw [TensorProduct.rid_tmul, one_smul] at hcounit
  rw [← hcounit, comul_iterate_leftInvariantDerivation, ← LinearMap.lTensor_comp_apply,
    tensorComponent_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- The counit of an iterated invariant derivation splits across any representation of
comultiplication, with independently specified iteration counts on its two factors. -/
theorem counit_iterate_add_leftInvariantDerivation
    (d : Derivation R H (CounitAlgebra R H R)) (h : H) {ι : Type*}
    (𝓡 : Coalgebra.Repr R h ι) (i j : ℕ) :
    Coalgebra.counit (R := R) ((leftInvariantDerivation d)^[i + j] h) =
      ∑ k ∈ 𝓡.index,
        Coalgebra.counit (R := R) ((leftInvariantDerivation d)^[i] (𝓡.left k)) *
          Coalgebra.counit (R := R) ((leftInvariantDerivation d)^[j] (𝓡.right k)) := by
  rw [Function.iterate_add_apply, iterate_leftInvariantDerivation_apply d j h,
    ← 𝓡.eq, map_sum]
  simp only [tensorComponent_tmul, LinearMap.comp_apply, FunLike.coe_pow_eq_iterate,
    Derivation.coeFn_coe]
  rw [Derivation.iterate_sum_smul, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- **Iterates of an invariant vector field are convolution powers at the identity**: the functional
`ε ∘ Dⁿ` is the `n`-th convolution power of the tangent vector `d = ε ∘ D`. -/
theorem toConv_counit_comp_pow_leftInvariantDerivation (d : Derivation R H (CounitAlgebra R H R))
    (n : ℕ) :
    WithConv.toConv (Coalgebra.counit (R := R) ∘ₗ (leftInvariantDerivation d).toLinearMap ^ n) =
      WithConv.toConv ((CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap) ^ n := by
  induction n with
  | zero => ext h; simp
  | succ n ih =>
    rw [pow_succ (WithConv.toConv _), ← ih]
    ext h
    have hn := counit_iterate_add_leftInvariantDerivation d h (Coalgebra.Repr.arbitrary R h) n 1
    rw [(Coalgebra.Repr.arbitrary R h).convMul_apply]
    simpa [FunLike.coe_pow_eq_iterate] using hn

/-- A left-invariant derivation with value `d` at the identity is the left-invariant
extension of `d`. -/
theorem eq_leftInvariantDerivation (D : Derivation R H H)
    (d : Derivation R H (CounitAlgebra R H R))
    (hε : ∀ h, Coalgebra.counit (R := R) (D h) = CounitAlgebra.algEquivSelf R H R (d h))
    (hΔ : ∀ h, Coalgebra.comul (R := R) (D h) =
      D.toLinearMap.lTensor H (Coalgebra.comul (R := R) h)) :
    D = leftInvariantDerivation d := by
  have hvalue : Coalgebra.counit (R := R) ∘ₗ D.toLinearMap =
      (CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap := LinearMap.ext hε
  ext h
  have hc := congrArg (tensorComponent (Coalgebra.counit (R := R))) (hΔ h)
  rw [LinearMap.lTensor_def, tensorComponent_map, hvalue, LinearMap.id_apply,
    ← leftInvariantDerivation_apply] at hc
  simpa [LinearMap.tensorComponent_def] using hc

/-- Scaling a tangent vector whose left-invariant derivation is locally nilpotent preserves local
nilpotence of its left-invariant derivation. -/
theorem exists_iterate_leftInvariantDerivation_smul_eq_zero
    {d : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) (t : R) :
    ∀ h, ∃ n, (leftInvariantDerivation (t • d))^[n] h = 0 := by
  simpa only [leftInvariantDerivation_smul] using
    (leftInvariantDerivation d).exists_iterate_smul_eq_zero hd t

/-- A natural multiple of a tangent vector whose left-invariant derivation is locally nilpotent
again has a locally nilpotent left-invariant derivation. -/
theorem exists_iterate_leftInvariantDerivation_nsmul_eq_zero
    {d : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) (m : ℕ) :
    ∀ h, ∃ n, (leftInvariantDerivation (m • d))^[n] h = 0 := by
  rw [← Nat.cast_smul_eq_nsmul R]
  exact exists_iterate_leftInvariantDerivation_smul_eq_zero hd _

/-- The negative of a tangent vector whose left-invariant derivation is locally nilpotent again has
a locally nilpotent left-invariant derivation. -/
theorem exists_iterate_leftInvariantDerivation_neg_eq_zero
    {d : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) :
    ∀ h, ∃ n, (leftInvariantDerivation (-d))^[n] h = 0 := by
  rw [← neg_one_smul R]
  exact exists_iterate_leftInvariantDerivation_smul_eq_zero hd _

/-- **A square-zero multiple of a tangent vector has a square-zero invariant vector field**: for
a scalar `s` with `s * s = 0`, the left-invariant derivation of `s • d` composed with itself
vanishes. In particular it is locally nilpotent, whatever `d` is. -/
theorem iterate_two_leftInvariantDerivation_smul_eq_zero {s : R} (hs : s * s = 0)
    (d : Derivation R H (CounitAlgebra R H R)) (h : H) :
    (leftInvariantDerivation (s • d))^[2] h = 0 := by
  rw [leftInvariantDerivation_smul, Derivation.iterate_smul_apply, pow_two, hs, zero_smul]

/-- **The left-invariant extension is injective**: a tangent vector is recovered from its
left-invariant derivation as the value `ε ∘ D` at the identity. -/
theorem leftInvariantDerivation_injective :
    Function.Injective (leftInvariantDerivation (R := R) (H := H)) := fun d e hde =>
  Derivation.ext fun h => (CounitAlgebra.algEquivSelf R H R).injective <| by
    rw [← counit_leftInvariantDerivation, hde, counit_leftInvariantDerivation]

/-- **Two tangent vectors commute exactly when their left-invariant derivations commute**: the
left-invariant extension is an injective homomorphism of Lie algebras. -/
theorem commute_leftInvariantDerivation_iff {d e : Derivation R H (CounitAlgebra R H R)} :
    Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e) ↔
      ⁅d, e⁆ = 0 := by
  rw [commute_iff_lie_eq, ← Derivation.commutator_coe_linear_map, ← LieHom.map_lie,
    ← map_eq_zero_iff _ (leftInvariantDerivation_injective (R := R) (H := H))]
  -- A derivation vanishes exactly when its underlying endomorphism does.
  simp only [LinearMap.ext_iff, Derivation.ext_iff, Derivation.coeFn_coe, LinearMap.zero_apply,
    _root_.zero_apply]

/-- Rescaling two tangent vectors with commuting left-invariant derivations keeps the
left-invariant derivations commuting. -/
theorem commute_leftInvariantDerivation_smul {d e : Derivation R H (CounitAlgebra R H R)}
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    (s t : R) :
    Commute (leftInvariantDerivation (s • d) : Module.End R H)
      (leftInvariantDerivation (t • e)) := by
  rw [leftInvariantDerivation_smul, leftInvariantDerivation_smul, Derivation.coe_smul_linearMap,
    Derivation.coe_smul_linearMap]
  exact (hde.smul_left s).smul_right t

/-- The sum of two tangent vectors with commuting locally nilpotent left-invariant derivations
has a locally nilpotent left-invariant derivation. By `commute_leftInvariantDerivation_iff` the
commutation hypothesis says that the bracket of the two tangent vectors vanishes. -/
theorem exists_iterate_leftInvariantDerivation_add_eq_zero
    {d e : Derivation R H (CounitAlgebra R H R)}
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)
    (he : ∀ h, ∃ n, (leftInvariantDerivation e)^[n] h = 0) :
    ∀ h, ∃ n, (leftInvariantDerivation (d + e))^[n] h = 0 := by
  rw [map_add]
  exact Derivation.exists_iterate_add_eq_zero_of_commute hde hd he

/-- If the left-invariant derivation `X_d` of a tangent vector `d` is locally nilpotent, then the
left-invariant derivations of the tangent vectors `(ad d) ^ m e` kill a given function once `m` is
large, uniformly in `e`. -/
theorem eventually_leftInvariantDerivation_ad_pow_eq_zero
    {d : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) (h : H) :
    ∀ᶠ m in Filter.atTop, ∀ e : Derivation R H (CounitAlgebra R H R),
      leftInvariantDerivation ((LieAlgebra.ad R _ d ^ m) e) h = 0 := by
  -- The values `X_e v` lie in the span of finitely many functions, so one power of `X_d` kills all.
  have hunif (v : H) : ∃ n, ∀ (e : Derivation R H (CounitAlgebra R H R)), ∀ m ≥ n,
      (leftInvariantDerivation d)^[m] (leftInvariantDerivation e v) = 0 := by
    simp only [leftInvariantDerivation_apply _ v]
    induction Coalgebra.comul (R := R) v using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨max m n, fun e i hi ↦ by
        rw [map_add, iterate_map_add, hm e i (le_of_max_le_left hi),
          hn e i (le_of_max_le_right hi), add_zero]⟩
    | tmul x y =>
      obtain ⟨n, hn⟩ := hd x
      refine ⟨n, fun e m hm ↦ ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [tensorComponent_tmul, Function.iterate_add_apply, ← Derivation.coeFn_coe,
        TauCeti.iterate_map_smul, Derivation.coeFn_coe, hn, smul_zero, iterate_map_zero]
  -- Induct on the power of `X_d` that kills `h`, using `X_⁅d, e⁆ h = X_d (X_e h) - X_e (X_d h)`.
  obtain ⟨n, hn⟩ := hd h
  induction n generalizing h with
  | zero =>
    rw [Function.iterate_zero_apply] at hn
    exact .of_forall fun m e ↦ by rw [hn, map_zero]
  | succ n ih =>
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
      (ih (leftInvariantDerivation d h) (by rwa [Function.iterate_succ_apply] at hn))
    obtain ⟨j, hj⟩ := hunif h
    refine Filter.eventually_atTop.2 ⟨m + j, fun i hi e ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hi)
    have hadd : leftInvariantDerivation ((LieAlgebra.ad R _ d ^ (m + i)) e) h =
        (leftInvariantDerivation d)^[i]
          (leftInvariantDerivation ((LieAlgebra.ad R _ d ^ m) e) h) := by
      clear hi
      induction i with
      | zero => rw [add_zero, Function.iterate_zero_apply]
      | succ i ihi =>
        rw [Function.iterate_succ_apply', ← ihi, ← add_assoc, pow_succ', mul_apply_eq_comp,
          LieAlgebra.ad_apply, LieHom.map_lie, Derivation.commutator_apply, sub_eq_self]
        exact hm (m + i) (Nat.le_add_right m i) e
    rw [hadd, hj _ i (Nat.le_of_add_le_add_left hi)]

end TauCeti.Bialgebra

namespace BialgHom

open TauCeti TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- Invariant derivations intertwine a bialgebra morphism and its tangent map. Geometrically,
the invariant vector fields attached to related tangent vectors are related by the group
morphism. No smoothness or antipode is needed. -/
@[simp]
theorem map_leftInvariantDerivation {K : Type*} [CommRing K] [_root_.Bialgebra R K]
    (f : H →ₐc[R] K) (d : Derivation R K (CounitAlgebra R K R)) (h : H) :
    f (leftInvariantDerivation (derivationComp f d) h) =
      leftInvariantDerivation d (f h) := by
  rw [← Derivation.coeFn_coe, ← Derivation.coeFn_coe,
    toLinearMap_leftInvariantDerivation, toLinearMap_leftInvariantDerivation]
  have hcore := Comodule.differential_corestrict H f d h
  let : Comodule R K H := Comodule.Corestrict f.toCoalgHom
  rw [← hcore]
  simpa only [CoalgHom.toComoduleHom_apply, BialgHom.toCoalgHom_apply] using
    f.toCoalgHom.toComoduleHom.map_differential d h

/-- Iterated invariant vector fields intertwine a bialgebra morphism and its differential. -/
@[simp]
theorem map_iterate_leftInvariantDerivation {K : Type*} [CommRing K] [Bialgebra R K]
    (f : H →ₐc[R] K) (d : Derivation R K (CounitAlgebra R K R)) (n : ℕ) (h : H) :
    f ((leftInvariantDerivation (derivationComp f d))^[n] h) =
      (leftInvariantDerivation d)^[n] (f h) :=
  Function.Semiconj.iterate_right (f.map_leftInvariantDerivation d) n h

/-- **Homomorphisms preserve locally nilpotent tangent vectors.** If the invariant vector field of
`d` is locally nilpotent, so is that of its image under the differential of a homomorphism of affine
monoids, here a bialgebra homomorphism `f` of coordinate rings in the opposite direction. -/
theorem exists_iterate_leftInvariantDerivation_derivationComp_eq_zero
    {K : Type*} [CommRing K] [Bialgebra R K] (f : H →ₐc[R] K)
    (d : Derivation R K (CounitAlgebra R K R))
    (hd : ∀ x, ∃ n, (leftInvariantDerivation d)^[n] x = 0) (x : H) :
    ∃ n, (leftInvariantDerivation (derivationComp f d))^[n] x = 0 := by
  -- The iterates at `x` contract the second factor of `Δ x` against `ε ∘ Dⁿ ∘ f`.
  have key (z : H ⊗[R] H) : ∃ n, ∀ m, n ≤ m → tensorComponent (Coalgebra.counit (R := R) ∘ₗ
      (leftInvariantDerivation (derivationComp f d)).toLinearMap ^ m) z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨n, hn⟩ := hd (f b)
      refine ⟨n, fun m hm ↦ ?_⟩
      have hb : Coalgebra.counit (R := R) ((leftInvariantDerivation (derivationComp f d))^[m] b) =
          0 := by
        rw [← CoalgHomClass.counit_comp_apply f, map_iterate_leftInvariantDerivation,
          ← Nat.sub_add_cancel hm, Function.iterate_add_apply, hn, iterate_map_zero, map_zero]
      simp [pow_apply_eq_iterate, hb]
    | add y z hy hz =>
      obtain ⟨n, hn⟩ := hy
      obtain ⟨k, hk⟩ := hz
      refine ⟨max n k, fun m hm ↦ ?_⟩
      rw [map_add, hn m (le_of_max_le_left hm), hk m (le_of_max_le_right hm), add_zero]
  obtain ⟨n, hn⟩ := key (Coalgebra.comul (R := R) x)
  exact ⟨n, by rw [iterate_leftInvariantDerivation_apply, hn n le_rfl]⟩

/-- Local nilpotence descends through a surjective coordinate map. In particular it restricts
to a closed subgroup whenever the tangent vector comes from that subgroup. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_surjective
    {K : Type*} [CommRing K] [Bialgebra R K] (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (d : Derivation R K (CounitAlgebra R K R))
    (hd : ∀ x, ∃ n, (leftInvariantDerivation (derivationComp f d))^[n] x = 0) :
    ∀ x, ∃ n, (leftInvariantDerivation d)^[n] x = 0 := by
  intro x
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨n, hn⟩ := hd y
  exact ⟨n, by rw [← map_iterate_leftInvariantDerivation, hn, map_zero]⟩

end BialgHom

namespace BialgEquiv

open TauCeti TauCeti.Bialgebra

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K]
  [Bialgebra R H] [Bialgebra R K]

/-- A change of Hopf coordinates preserves and reflects local nilpotence of the invariant
vector field. Neither smoothness nor an antipode is required. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_iff (e : H ≃ₐc[R] K)
    (d : Derivation R K (CounitAlgebra R K R)) :
    (∀ x, ∃ n, (leftInvariantDerivation (derivationComp e.toBialgHom d))^[n] x = 0) ↔
      ∀ x, ∃ n, (leftInvariantDerivation d)^[n] x = 0 :=
  ⟨e.toBialgHom.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective e.surjective d,
    e.toBialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero d⟩

end BialgEquiv

namespace Derivation

open TauCeti

variable {R H : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing H] [Bialgebra R H]

/-- **In characteristic zero, a tangent vector at the identity vanishes on nilpotent
functions.** The base ring may be any domain of characteristic zero. -/
theorem apply_eq_zero_of_isNilpotent (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
    {x : H} (hx : IsNilpotent x) : d x = 0 := by
  -- The left-invariant extension sends `x` into the prime ideal `ker ε`, whose residue
  -- ring is the characteristic-zero domain `R`; its counit is the original tangent value.
  have _ : (Bialgebra.AugmentationIdeal R H).IsPrime := RingHom.ker_isPrime _
  have hmem := (Bialgebra.leftInvariantDerivation d).apply_mem_of_isNilpotent
    (p := Bialgebra.AugmentationIdeal R H) (fun n hn ↦ by simpa using hn) hx
  rw [RingHom.mem_ker] at hmem
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
  rw [← Bialgebra.counit_leftInvariantDerivation, map_zero]
  exact hmem

section AdNilpotent

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]

/-- **Tangent vectors with locally nilpotent vector fields are `ad`-nilpotent.** Let the cotangent
space at the identity be a finite module. If the left-invariant derivation of a tangent vector `d`
is locally nilpotent, then `ad d` is nilpotent. -/
theorem isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
    {d : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hd : ∀ h, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0) :
    IsNilpotent (LieAlgebra.ad R _ d) := by
  -- A tangent vector is determined by its values on finitely many functions.
  let c := (cotangentLinearEquiv (R := R) (A := H) (B := R)).symm
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := Bialgebra.CotangentSpace R H)
  have hev : ∀ᶠ m in Filter.atTop, ∀ x ∈ S, ∀ e, c ((LieAlgebra.ad R _ d ^ m) e) x = 0 := by
    refine S.eventually_all.2 fun x _ ↦ ?_
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective R H x
    filter_upwards [Bialgebra.eventually_leftInvariantDerivation_ad_pow_eq_zero hd h] with m hm e
    obtain ⟨φ, hφ⟩ := c.symm.surjective ((LieAlgebra.ad R _ d ^ m) e)
    have h' := congrArg (Coalgebra.counit (R := R)) (hm e)
    rw [Bialgebra.counit_leftInvariantDerivation, map_zero, ← hφ, LinearEquiv.symm_symm,
      cotangentLinearEquiv_apply_apply] at h'
    rw [← hφ, LinearEquiv.apply_symm_apply]
    exact (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective (h'.trans (map_zero _).symm)
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨m, LinearMap.ext fun e ↦ c.map_eq_zero_iff.1 (LinearMap.ext_on hS fun x hx ↦ hm x hx e)⟩

end AdNilpotent

end Derivation

namespace TauCeti.Bialgebra

variable {k H : Type*} [Field k] [CharZero k] [CommRing H] [_root_.Bialgebra k H]

/-- **Over a field of characteristic zero, nilpotent functions vanish to second order at the
identity**: the nilradical lies in the square of the augmentation ideal. Equivalently, the
reduced closed subscheme has the same tangent space at the identity. -/
theorem nilradical_le_augmentationIdeal_sq :
    nilradical H ≤ AugmentationIdeal k H ^ 2 := by
  intro x hx
  have hx' : IsNilpotent x := mem_nilradical.mp hx
  have hxI : x ∈ AugmentationIdeal k H := (hx'.map (_root_.Bialgebra.counitAlgHom k H)).eq_zero
  rw [← (AugmentationIdeal k H).toCotangent_eq_zero ⟨x, hxI⟩,
    ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  have hf := Derivation.cotangentLinearEquiv_symm_toCotangent
    (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) f) ⟨x, hxI⟩
  rw [LinearEquiv.symm_apply_apply] at hf
  rw [hf, Derivation.apply_eq_zero_of_isNilpotent _ hx', map_zero]

end TauCeti.Bialgebra

namespace TauCeti.Bialgebra

section Converse

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H] [Module.Projective R H]

/-- **Local nilpotence on finite subcomodules implies local nilpotence of the invariant vector
field.** When `H` is projective over `R`, every element of `H` belongs to a finite subcomodule of
the regular comodule, so local nilpotence of `Comodule.differential d` on all finite subcomodules of
`H` implies local nilpotence of `leftInvariantDerivation d` on `H`. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_forall_subcomodule
    {d : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ N : Subcomodule R H H, Module.Finite R N.toSubmodule →
      ∀ x : N, ∃ n, (Comodule.differential (R := R) (H := H) (M := N) d ^ n) x = 0)
    (h : H) : ∃ n, (leftInvariantDerivation d)^[n] h = 0 := by
  obtain ⟨N, hN, hh⟩ := Subcomodule.exists_finite_subcomodule_mem (R := R) (C := H) h
  obtain ⟨n, hn⟩ := hd N hN ⟨h, hh⟩
  refine ⟨n, ?_⟩
  simpa only [← pow_apply_eq_iterate, hn, ZeroMemClass.coe_zero] using
    ((semiconj_subtypeVal_differential_leftInvariantDerivation N d).iterate_right n ⟨h, hh⟩).symm

/-- **Nilpotence on finite subcomodules implies local nilpotence of the invariant vector field.** -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isNilpotent
    {d : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ N : Subcomodule R H H, Module.Finite R N.toSubmodule →
      IsNilpotent (Comodule.differential (R := R) (H := H) (M := N) d))
    (h : H) : ∃ n, (leftInvariantDerivation d)^[n] h = 0 :=
  exists_iterate_leftInvariantDerivation_eq_zero_of_forall_subcomodule
    (fun N hN ↦ (hd N hN).exists_pow_apply_eq_zero) h

end Converse

section ConvolutionAction

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

open WithConv Comodule in
/-- **Left-invariant vector fields are locally nilpotent when the regular representation is
locally unipotent.** Let `H` be a commutative bialgebra over a commutative ring. If every linear
functional on `H` vanishing at `1` acts locally nilpotently on the regular representation, then
the left-invariant derivation of every tangent vector at the identity is locally nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_convolutionAction
    (hH : ∀ f : WithConv (H →ₗ[R] R), f.ofConv 1 = 0 →
      ∀ x : H, ∃ n : ℕ, (convolutionAction (R := R) (C := H) (M := H) f ^ n) x = 0)
    (d : Derivation R H (CounitAlgebra R H R)) (h : H) :
    ∃ n, (leftInvariantDerivation d)^[n] h = 0 := by
  -- The left-invariant derivation is the action of the tangent vector on the regular
  -- representation, and a tangent vector vanishes at `1`.
  have hd : (leftInvariantDerivation d).toLinearMap =
      convolutionAction (R := R) (C := H) (M := H)
        (toConv ((CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap)) :=
    LinearMap.ext fun x ↦ by simp [leftInvariantDerivation_apply]
  have hone : (toConv ((CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ
      d.toLinearMap)).ofConv 1 = 0 := by
    rw [ofConv_toConv, LinearMap.comp_apply, Derivation.coeFn_coe, d.map_one_eq_zero, map_zero]
  obtain ⟨n, hn⟩ := hH _ hone h
  exact ⟨n, by rwa [← hd, pow_apply_eq_iterate] at hn⟩

end ConvolutionAction

end TauCeti.Bialgebra

