/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.Restricted
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.RepresentationTheory.Tensor.Restricted.Admissible
import TauCeti.RepresentationTheory.Tensor.Restricted.Irreducible

/-!
# Restricted tensor products of representations of the local points

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `ρ_v` be a representation of `G(K_v)` for every finite place `v`, with a vector `w_v` which
for almost all `v` is fixed by the integral points `𝓗(𝒪_v)` of an integral model of `G`. The
restricted tensor product `⨂'_v ρ_v` with respect to the `w_v` is a representation of the group
`G(𝔸_{K,f})` of finite adelic points, on which `x` acts through its local components:

`x • ⨂ₜ f = ⨂ₜ (ρ_v (p_v x) (f_v))`.

It does not depend on the integral model. If the `ρ_v` are smooth, so is the restricted tensor
product; it is admissible if the `ρ_v` are and almost all of them have at most a line of vectors
fixed by `𝓗(𝒪_v)`; and it is irreducible if the `ρ_v` are irreducible and admissible, over an
algebraically closed field, if almost all references `w_v` are nonzero and the completed local rings
`𝒪_v` are compact.

## Main definitions

* `TauCeti.IntegralModel.SIntegerModel.restrictedTensor`: the representation of `G(𝔸_{K,f})`.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.restrictedTensor_tprod`: the action on pure tensors.
* `TauCeti.IntegralModel.SIntegerModel.restrictedTensor_eq`: independence of the integral model.
* `TauCeti.IntegralModel.SIntegerModel.isInvariantSesqForm_restrictedTensor_iff`: the invariant
  sesquilinear forms are those of the representation of the restricted product of the `G(K_v)`, so
  that the results of `TauCeti.RepresentationTheory.Tensor.Restricted.SesquilinearForm` apply.
* `TauCeti.IntegralModel.SIntegerModel.isSmooth_restrictedTensor`,
  `TauCeti.IntegralModel.SIntegerModel.isAdmissible_restrictedTensor`,
  `TauCeti.IntegralModel.SIntegerModel.isIrreducible_restrictedTensor`: smoothness, admissibility
  and irreducibility.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183, §2.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.6, for the finite adelic points as a restricted product.
-/

public section

noncomputable section

open Filter IsDedekindDomain Representation TauCeti.RestrictedTensor
open scoped RestrictedProduct

namespace TauCeti.IntegralModel.SIntegerModel

open AdelicPoints

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (HeightOneSpectrum R)]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {H : Type u} [CommRing H] [HopfAlgebra K H] {S S' : Set (HeightOneSpectrum R)}
  (M : SIntegerModel R K H S) (N : SIntegerModel R K H S') (hS : S.Finite) (hS' : S'.Finite)

section Def

variable {A : Type*} [CommSemiring A] {W : HeightOneSpectrum R → Type*} [∀ v, AddCommMonoid (W v)]
  [∀ v, Module A (W v)] (ρ : ∀ v, Representation A (LocalPoints R K H v) (W v)) (w : ∀ v, W v)

/-- **The restricted tensor product of representations of the local points**, as a representation of
the finite adelic points `G(𝔸_{K,f})`. The vector `w v` has to be fixed by the integral points at
`v` of the integral model `M` for almost all `v`. -/
def restrictedTensor (hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, ρ v g (w v) = w v) :
    Representation A (FiniteAdelicPoints R K H) (RestrictedTensor A W w) :=
  (Representation.restrictedTensor ρ w hw).comp
    ((M.restrictedProductContinuousMulEquiv hS :
      FiniteAdelicPoints R K H ≃* Πʳ v, [LocalPoints R K H v, M.level v]) :
      FiniteAdelicPoints R K H →* Πʳ v, [LocalPoints R K H v, M.level v])

variable (hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, ρ v g (w v) = w v)

/-- The restricted tensor product is the pullback of the representation of the restricted product
of the local points along the comparison given by the integral model. -/
theorem restrictedTensor_def :
    M.restrictedTensor hS ρ w hw = (Representation.restrictedTensor ρ w hw).comp
      ((M.restrictedProductContinuousMulEquiv hS :
        FiniteAdelicPoints R K H ≃* Πʳ v, [LocalPoints R K H v, M.level v]) :
        FiniteAdelicPoints R K H →* Πʳ v, [LocalPoints R K H v, M.level v]) :=
  (rfl)

variable {ρ w}

include hw in
omit [DecidableEq (HeightOneSpectrum R)] in
/-- The local components of a finite adelic point fix almost all references. -/
theorem finite_setOf_finiteLocalProjection_apply_ref_ne (x : FiniteAdelicPoints R K H) :
    {v | ρ v (finiteLocalProjection R K H v x) (w v) ≠ w v}.Finite := by
  refine eventually_cofinite.1 ?_
  filter_upwards [hw, M.eventually_finiteLocalProjection_mem_level x] with v hv hx
  exact hv _ hx

/-- A finite adelic point acts on a pure tensor through its local components. -/
@[simp]
theorem restrictedTensor_tprod (x : FiniteAdelicPoints R K H) (f : ∀ v, W v)
    (hf : {v | f v ≠ w v}.Finite) :
    M.restrictedTensor hS ρ w hw x (RestrictedTensor.tprod A w f hf) =
      RestrictedTensor.tprod A w (fun v ↦ ρ v (finiteLocalProjection R K H v x) (f v))
        (finite_setOf_map_ne (fun v ↦ ρ v (finiteLocalProjection R K H v x))
          (M.finite_setOf_finiteLocalProjection_apply_ref_ne hw x) hf) := by
  simp [restrictedTensor_def]

/-- **Independence of the integral model.** The restricted tensor products defined by two integral
models, away from finite sets of places, are the same representation of `G(𝔸_{K,f})`. -/
theorem restrictedTensor_eq (hw' : ∀ᶠ v in cofinite, ∀ g ∈ N.level v, ρ v g (w v) = w v) :
    M.restrictedTensor hS ρ w hw = N.restrictedTensor hS' ρ w hw' :=
  MonoidHom.ext fun x ↦ hom_ext_tprod fun f hf ↦ by simp

/-- A sesquilinear form on a restricted tensor product of representations of the local points is
invariant under the finite adelic points exactly when it is invariant under the restricted product
of the local points. -/
theorem isInvariantSesqForm_restrictedTensor_iff [StarRing A]
    {B : RestrictedTensor A W w →ₗ⋆[A] RestrictedTensor A W w →ₗ[A] A} :
    IsInvariantSesqForm (M.restrictedTensor hS ρ w hw) B ↔
      IsInvariantSesqForm (Representation.restrictedTensor ρ w hw) B := by
  rw [restrictedTensor_def]
  exact isInvariantSesqForm_comp_iff_of_surjective
    (M.restrictedProductContinuousMulEquiv hS).surjective

/-- A restricted tensor product of smooth representations of the local points is smooth. -/
instance isSmooth_restrictedTensor [∀ v, IsSmooth (ρ v)] :
    IsSmooth (M.restrictedTensor hS ρ w hw) := by
  have := Representation.isSmooth_restrictedTensor hw M.isOpen_level
  rw [restrictedTensor_def]
  exact IsSmooth.comp (M.restrictedProductContinuousMulEquiv hS).continuous

end Def

section Field

variable {k : Type*} [Field k] {W : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)]
  [∀ v, Module k (W v)] {ρ : ∀ v, Representation k (LocalPoints R K H v) (W v)} {w : ∀ v, W v}
  (hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, ρ v g (w v) = w v) [∀ v, IsAdmissible (ρ v)]

/-- A restricted tensor product of admissible representations of the local points is admissible, if
for almost all `v` the vectors fixed by the integral points at `v` form a space of dimension at most
one. -/
theorem isAdmissible_restrictedTensor (hsph : ∀ᶠ v in cofinite,
    Module.finrank k (invariants ((ρ v).comp (M.level v).subtype)) ≤ 1) :
    IsAdmissible (M.restrictedTensor hS ρ w hw) := by
  have := Representation.isAdmissible_restrictedTensor hw M.isOpen_level hsph
  rw [restrictedTensor_def]
  exact (isAdmissible_comp_continuousMulEquiv_iff _).2 this

/-- **A restricted tensor product of irreducible admissible representations of the local points is
irreducible**, over an algebraically closed field, if almost all references are nonzero and the
local integers are compact. -/
theorem isIrreducible_restrictedTensor [IsAlgClosed k]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (hρ : ∀ v, (ρ v).IsIrreducible) (hw0 : ∀ᶠ v in cofinite, w v ≠ 0) :
    (M.restrictedTensor hS ρ w hw).IsIrreducible := by
  have := M.finiteType
  rw [restrictedTensor_def, MulEquiv.isIrreducible_comp_equiv_iff]
  exact isIrreducible_restrictedTensor_of_isAdmissible hw (fun v ↦
    let ⟨U⟩ := nonempty_compactOpenSubgroup_localPoints (H := H) v
    ⟨U.toOpenSubgroup, U.isCompact⟩) hρ hw0

end Field

end TauCeti.IntegralModel.SIntegerModel
