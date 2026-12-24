/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Existence
import TauCeti.RingTheory.Isocrystal.SlopeSpace.LocalField

/-!
# The Newton morphism over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `σ` the arithmetic Frobenius of `Breve E`. For every affine group `G` over `E`, not
necessarily of finite type, this file defines the Newton morphism `ν_b : D → G_{Breve E}` of a point
`b ∈ G(Breve E)`, and shows that it induces the slope decomposition of the isocrystal attached to
`b` and any representation of `G`. This holds in both characteristics.

The general construction of `TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic` needs the
slope decomposition of the regular representation, which is infinite-dimensional. Every
representation is the union of its finite-dimensional subrepresentations, to which the
Dieudonné–Manin theorem applies. This argument is given over the fraction field of any complete
discrete valuation ring with algebraically closed residue field of positive characteristic.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.newtonHom b`: the Newton morphism of `b ∈ G(Breve E)`. It
  involves no choice of a uniformizer
  (`TauCeti.MaxUnramifiedCompletion.newtonHom_eq_of_irreducible`).

## Main results

* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite`: the slope spaces
  of a representation span if those of its finite-dimensional subrepresentations do.
* `TauCeti.Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top`: the slope spaces of a
  representation, of any dimension, span.
* `TauCeti.MaxUnramifiedCompletion.weightSpace_newtonHom`: for every representation `V`, the weight
  spaces of `Breve E ⊗[E] V` for `ν_b` are its slope spaces.
* `TauCeti.MaxUnramifiedCompletion.eq_newtonHom`: this determines `ν_b`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_apply_of_mem`: `ν_b` sends a function `x` of slope `q`
  to `ε(x) [q]`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_mapDomain_apply`,
  `TauCeti.MaxUnramifiedCompletion.newtonHom_comp_map`: `ν_b` is functorial in `G`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_mul_mul_mapValue_inv`: `ν_{g b σ(g)⁻¹} = g ν_b g⁻¹`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_comp_pointConjugation_of_mul_mul_inv_eq`: an element
  `g` with `g b σ(g)⁻¹ = b` centralizes `ν_b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open IsLocalRing Module Multiplicative ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti

section Subcomodule

variable {E L H V : Type*} [Field E] [Field L] [Algebra E L] [Ring H] [Bialgebra E H]
  [AddCommGroup V] [Module E V] [Comodule E H V] {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {π : L}

/-- **Reduction to finite-dimensional representations.** If the slope spaces of `b ∘ (σ ⊗ id)` span
`L ⊗[E] N` for every finite-dimensional subrepresentation `N` of `V`, then they span `L ⊗[E] V`. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite
    (h : ∀ N : Subcomodule E H V, Module.Finite E N →
      ⨆ q, (semilinearEndOfPoint N σ b).slopeSpace π q = ⊤) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace π q = ⊤ := by
  -- `V` is the union of its finite-dimensional subcomodules.
  let ι := {N : Subcomodule E H V // Module.Finite E N}
  refine LinearMap.iSup_slopeSpace_eq_top_of_iSup_range
    (Θ := fun N : ι ↦ semilinearEndOfPoint N.val σ b)
    (fun N ↦ (Subcomodule.subtype N.val).toLinearMap.baseChange L)
    (fun N ↦ map_semilinearEndOfPoint σ (Subcomodule.subtype N.val) b) ?_
    fun N ↦ h N.val N.property
  refine (Submodule.eq_top_iff').2 fun x ↦ ?_
  induction x with
  | add x y hx hy => exact add_mem hx hy
  | tmul a v =>
    obtain ⟨N, hN, hv⟩ := Subcomodule.exists_finite_subcomodule_mem (R := E) (C := H) v
    exact Submodule.mem_iSup_of_mem (⟨N, hN⟩ : ι) ⟨a ⊗ₜ ⟨v, hv⟩, by simp⟩

end Subcomodule

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {E L H : Type*} [Field E] [Field L] [Algebra O L] [IsFractionRing O L] [Algebra E L]
  {σ : L →ₐ[E] L} [Ring H] [HopfAlgebra E H]

/-- **The slope spaces of a representation span.** Let `O` be a complete discrete valuation ring
with algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of `O`
which fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be
its extension to the fraction field `L`. If `σ` is linear over a subfield `E`, then for every
representation `V` of an affine group `G` over `E`, of any dimension, and every `b ∈ G(L)`, the
slope spaces of `b ∘ (σ ⊗ id)` span `L ⊗[E] V`. -/
theorem Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V] (b : WithConv (H →ₐ[E] L)) :
    ⨆ q, (semilinearEndOfPoint V σ b).slopeSpace (algebraMap O L π) q = ⊤ :=
  iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite fun _ _ ↦
    LinearMap.iSup_slopeSpace_eq_top hσ hf hφ hπ hφπ
      (semilinearEndOfPoint_injective σ.injective b)

end DiscreteValuationRing

namespace MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*}

section Hopf

variable [Ring H] [HopfAlgebra E H]

/-- **The slope spaces of a representation over `Breve E` span**: for every representation `V` of an
affine group `G` over `E`, of any dimension, and every `b ∈ G(Breve E)`, the slope spaces of
`b ∘ (σ ⊗ id)` span `Breve E ⊗[E] V`. -/
theorem iSup_slopeSpace_semilinearEndOfPoint_eq_top {π : 𝒪[E]} (hπ : Irreducible π)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V]
    (b : WithConv (H →ₐ[E] Breve E)) :
    ⨆ q, (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q = ⊤ :=
  Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_forall_finite fun _ _ ↦
    iSup_slopeSpace_eq_top hπ (Comodule.semilinearEndOfPoint_injective (frobenius E).injective b)

/-- **The slope decomposition of a representation over `Breve E`**: for every representation `V` of
an affine group `G` over `E`, of any dimension, and every `b ∈ G(Breve E)`, the space `Breve E ⊗[E]
V` is the internal direct sum of the slope spaces of `b ∘ (σ ⊗ id)`. -/
theorem isInternal_slopeSpace_semilinearEndOfPoint {π : 𝒪[E]} (hπ : Irreducible π)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V] (b : WithConv (H →ₐ[E] Breve E)) :
    DirectSum.IsInternal ((Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E)
      b).slopeSpace (algebraMap E (Breve E) π)) :=
  isInternal_slopeSpace hπ (iSup_slopeSpace_semilinearEndOfPoint_eq_top hπ V b)

/-- **The Newton morphism** `ν_b : D → G_{Breve E}` of a point `b ∈ G(Breve E)`, as a morphism from
the coordinate ring of `G_{Breve E}` to that of the slope protorus `D`. It is constructed with a
chosen uniformizer of `E`, on which it does not depend (`newtonHom_eq_of_irreducible`), and it is
characterized by `weightSpace_newtonHom` and `eq_newtonHom`. -/
noncomputable def newtonHom (b : WithConv (H →ₐ[E] Breve E)) :
    Breve E ⊗[E] H →ₐc[Breve E] SlopeProtorus.CoordinateRing (Breve E) :=
  haveI hπ := (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec
  SlopeProtorus.newtonHom hπ.algebraMap_breve_ne_zero (AlgHomClass.commutes _ _)
    (isInternal_slopeSpace_semilinearEndOfPoint hπ H b)

variable (b : WithConv (H →ₐ[E] Breve E)) {π : 𝒪[E]}

/-- **The Newton morphism does not depend on the uniformizer**: every uniformizer `π` of `E` gives
the same `ν_b`. -/
theorem newtonHom_eq_of_irreducible (hπ : Irreducible π) :
    newtonHom b = SlopeProtorus.newtonHom hπ.algebraMap_breve_ne_zero (AlgHomClass.commutes _ _)
      (isInternal_slopeSpace_semilinearEndOfPoint hπ H b) :=
  SlopeProtorus.eq_newtonHom _ _ _ fun q ↦
    (slopeSpace_eq_of_irreducible hπ
      (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec q).le.trans
      (SlopeProtorus.slopeSpace_le_weightSpace_newtonHom H _ _ _ q)

/-- The Newton morphism sends a function `x` of slope `q` to `ε(x) [q]`, where `ε` is the counit. -/
theorem newtonHom_apply_of_mem (hπ : Irreducible π) {q : ℚ} {x : Breve E ⊗[E] H}
    (hx : x ∈ (Comodule.semilinearEndOfPoint H (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q) :
    newtonHom b x = MonoidAlgebra.single (ofAdd q) (Coalgebra.counit (R := Breve E) x) := by
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.newtonHom_apply_of_mem _ _ _ hx

attribute [local instance] Comodule.baseChange

/-- **The Newton morphism induces the slope decomposition of every representation**: for every
representation `V` of `G` and every `q ∈ ℚ`, the `q`-weight space of `Breve E ⊗[E] V` for `ν_b` is
the slope space of slope `q` of `b ∘ (σ ⊗ id)`. -/
theorem weightSpace_newtonHom (hπ : Irreducible π) (V : Type*) [AddCommGroup V] [Module E V]
    [Comodule E H V] (q : ℚ) :
    DiagonalizableGroup.weightSpace (Breve E ⊗[E] V) (newtonHom b).toCoalgHom (ofAdd q) =
      (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
        (algebraMap E (Breve E) π) q := by
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.weightSpace_newtonHom _ _ _
    (iSup_slopeSpace_semilinearEndOfPoint_eq_top hπ V b) q

/-- **Uniqueness of the Newton morphism**: `ν_b` is the only homomorphism `ν : D → G_{Breve E}` such
that the functions of slope `q` on `G_{Breve E}` have weight `q` for `ν`. -/
theorem eq_newtonHom (hπ : Irreducible π)
    {ν : Breve E ⊗[E] H →ₐc[Breve E] SlopeProtorus.CoordinateRing (Breve E)}
    (hν : ∀ q, (Comodule.semilinearEndOfPoint H (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q ≤
        DiagonalizableGroup.weightSpace (Breve E ⊗[E] H) ν.toCoalgHom (ofAdd q)) :
    ν = newtonHom b := by
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.eq_newtonHom _ _ _ hν

/-- **Functoriality of the Newton morphism**, on elements: for a morphism `f` of coordinate rings, that is, a
homomorphism of affine groups in the opposite direction, the Newton morphism of the image `b ∘ f` of
`b` is the composite of the Newton morphism of `b` with the scalar extension of `f`. -/
theorem newtonHom_mapDomain_apply {H' : Type*} [Ring H'] [HopfAlgebra E H'] (f : H' →ₐc[E] H)
    (x : Breve E ⊗[E] H') :
    newtonHom (BialgHom.mapDomain (A := Breve E) f b) x =
      newtonHom b (f.toLinearMap.baseChange (Breve E) x) :=
  SlopeProtorus.newtonHom_mapDomain_apply _ _ _ f _ x

/-- **Functoriality of the Newton morphism**, as an equality of morphisms of bialgebras. -/
theorem newtonHom_comp_map {H' : Type*} [Ring H'] [HopfAlgebra E H'] (f : H' →ₐc[E] H) :
    (newtonHom b).comp (Bialgebra.TensorProduct.map (BialgHom.id (Breve E) (Breve E)) f) =
      newtonHom (BialgHom.mapDomain (A := Breve E) f b) :=
  SlopeProtorus.newtonHom_comp_map _ _ _ f _

variable (H) in
/-- The Newton morphism of the unit point is the trivial homomorphism. -/
@[simp]
theorem newtonHom_one : newtonHom (1 : WithConv (H →ₐ[E] Breve E)) =
    (Bialgebra.unitBialgHom (Breve E) (SlopeProtorus.CoordinateRing (Breve E))).comp
      (Bialgebra.counitBialgHom (Breve E) (Breve E ⊗[E] H)) :=
  SlopeProtorus.newtonHom_one _ _ _

/-- **The Newton morphism on characters**: if the value at `b` of a character `x` of `G` is `π ^ m`,
then the composite of `x` with `ν_b` is the character of `D` of slope `m`. -/
theorem newtonHom_one_tmul_of_isGroupLikeElem (hπ : Irreducible π) {x : H}
    (hx : IsGroupLikeElem E x) {m : ℤ} (hm : b.ofConv x = algebraMap E (Breve E) π ^ m) :
    newtonHom b (1 ⊗ₜ x) = MonoidAlgebra.single (ofAdd (m : ℚ)) 1 := by
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.newtonHom_one_tmul_of_isGroupLikeElem _ _ _ hx hm

end Hopf

section Conjugation

variable [CommRing H] [HopfAlgebra E H] (b : WithConv (H →ₐ[E] Breve E))

/-- **The Newton morphism of a `σ`-conjugate**: `ν_{g b σ(g)⁻¹} = g ν_b g⁻¹`. So the conjugacy class
of `ν_b` depends only on the class of `b` in Kottwitz's set `B(G)`. -/
theorem newtonHom_mul_mul_mapValue_inv (g : WithConv (H →ₐ[E] Breve E)) :
    newtonHom (g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹) =
      (newtonHom b).comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := Breve E) g)).toBialgHom :=
  SlopeProtorus.newtonHom_mul_mul_mapValue_inv _ _ _ g _

/-- **The `σ`-centralizer of `b` centralizes the Newton morphism**: if `g b σ(g)⁻¹ = b`, then
`g ν_b g⁻¹ = ν_b`. -/
theorem newtonHom_comp_pointConjugation_of_mul_mul_inv_eq {g : WithConv (H →ₐ[E] Breve E)}
    (hg : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ = b) :
    (newtonHom b).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) g)).toBialgHom = newtonHom b := by
  rw [← newtonHom_mul_mul_mapValue_inv, hg]

end Conjugation

end MaxUnramifiedCompletion

end TauCeti
