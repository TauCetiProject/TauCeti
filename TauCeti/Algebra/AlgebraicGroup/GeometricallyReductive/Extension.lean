/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SemidirectProduct
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.ShortExact
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReductive.Finite
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReductive.Subgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Geometric reductivity and extensions

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups over a field. This file proves
that `G` is geometrically reductive exactly when `N` and `Q` are. Neither reducedness nor finite
type is assumed.

Suppose that `N` and `Q` are geometrically reductive, and let `φ` be a nonzero invariant functional
on a finite-dimensional representation `V` of `G`. For some `d > 0` there is an `N`-invariant `F` in
`Symᵈ V` with `F(φ) ≠ 0`. The `N`-invariants of `Symᵈ V` are a representation of `Q`, on which
evaluation at `φ` is an invariant functional. So `Q` has an invariant polynomial `E` in these
`N`-invariants with a nonzero value at evaluation at `φ`, and multiplying out `E` gives the required
invariant of `Sym V`. In the other direction, geometric reductivity passes to quotients and to
normal subgroups.

Since finite group schemes are geometrically reductive, `G` is geometrically reductive exactly when
`N` is, if `Q` is finite. So an affine group of finite type is geometrically reductive exactly when
its identity component is, and a semidirect product `N ⋊ Q` with `Q` finite is geometrically
reductive exactly when `N` is.

## Main results

* `TauCeti.CommHopfAlgCat.IsShortExact.exists_lift_eq_apply_pow`: invariant polynomials in the
  `N`-fixed vectors of a representation of `G`, if `Q` is geometrically reductive.
* `TauCeti.Bialgebra.IsGeometricallyReductive.of_isShortExact`: an extension of geometrically
  reductive groups is geometrically reductive.
* `TauCeti.CommHopfAlgCat.IsShortExact.isGeometricallyReductive_iff`: `G` is geometrically reductive
  exactly when `Q` and `N` are.
* `TauCeti.CommHopfAlgCat.IsShortExact.isGeometricallyReductive_iff_of_moduleFinite`: the case of a
  finite quotient `Q`.
* `TauCeti.HopfIdeal.IsNormal.isGeometricallyReductive_iff_of_moduleFinite`: the version for a
  normal closed subgroup.
* `TauCeti.FiniteTypeCommHopfAlgCat.isGeometricallyReductive_iff_identityComponent`: reduction to
  the identity component.
* `TauCeti.GrpObj.Action.isGeometricallyReductive_coordinateHopfAlgebra_iff`: semidirect products.

## References

* H. Borsari, W. Ferrer Santos, *Geometrically reductive Hopf algebras*, J. Algebra **152** (1992),
  65–77.
-/

public section

open scoped TensorProduct
open CategoryTheory TauCeti.ComoduleAlgebra TauCeti.Bialgebra

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u v w

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

variable {k : Type u} [Field k] {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N}

/-- In a short exact sequence `1 → N → G → Q → 1`, the quotient `Q` is geometrically reductive if
`G` is. -/
theorem isGeometricallyReductive_quotient (h : IsShortExact p i)
    (hG : IsGeometricallyReductive k G) : IsGeometricallyReductive k Q :=
  p.hom.isGeometricallyReductive_of_injective h.faithfullyFlat.injective hG

/-- The homogeneous polynomial functions of degree `d` on a representation of `G`, as a subcomodule
of the comodule algebra of all polynomial functions. -/
private noncomputable def homogeneousSubcomodule (G : _root_.CommHopfAlgCat.{v} k) (V : Type w)
    [AddCommMonoid V] [Module k V] [Comodule k G V] (d : ℕ) :
    Subcomodule k G (SymmetricAlgebra k V) :=
  .ofSubmodule (SymmetricAlgebra.homogeneousSubmodule k V d) fun x hx ↦ by
    rw [← LinearMap.rTensor_def, ← DirectSum.decomposeTensor_apply]
    exact symmetricAlgebra_coact_mem_decomposeTensor hx

/-- If `N` is geometrically reductive, then a nonzero `G`-invariant functional `φ` on `V` has an
`N`-invariant polynomial function of positive degree that does not vanish at it. -/
private theorem exists_mem_fixedSubcomodule (h : IsShortExact p i)
    (hN : IsGeometricallyReductive k N) {V : Type w} [AddCommGroup V] [Module k V] [Comodule k G V]
    [Module.Finite k V] {φ : Module.Dual k V} (h0 : φ ≠ 0)
    (hφ : ∀ v : V, φ.rTensor G (Comodule.coact (R := k) (C := G) v) = φ v ⊗ₜ[k] 1) :
    ∃ d > 0, ∃ F ∈ h.fixedSubcomodule (homogeneousSubcomodule G V d),
      SymmetricAlgebra.lift φ (F : SymmetricAlgebra k V) ≠ 0 := by
  let _ : Comodule k N V := Comodule.Corestrict i.hom.toCoalgHom
  obtain ⟨d, hd, F, hF, hFd, hF0⟩ := hN.exists_lift_ne_zero h0 fun v ↦ by
    simpa [LinearMap.rTensor_def, TensorProduct.map_map] using
      congr(TensorProduct.map (.id : k →ₗ[k] k) i.hom.toCoalgHom.toLinearMap $(hφ v))
  rw [i.hom.symmetricAlgebra_corestrict, mem_coinvariants_corestrict_iff] at hF
  let D := homogeneousSubcomodule G V d
  let F' : D := ⟨F, hFd⟩
  refine ⟨d, hd, F', ?_, hF0⟩
  -- The invariance of `F` can be tested in the symmetric algebra.
  rw [h.mem_fixedSubcomodule_iff]
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := N) (SMulMemClass.subtype D)
    Subtype.val_injective
  rw [← LinearMap.lTensor_rTensor_comm, Subcomodule.subtype_rTensor_coact, LinearMap.rTensor_tmul]
  -- Both sides use the linear map that underlies `i`, reached through different coercions.
  rwa [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id, ← LinearMap.lTensor_def,
    show (i.hom : G →ₐ[k] N).toLinearMap = i.hom from LinearMap.ext fun _ ↦ by simp] at hF

/-- **Invariants of an extension from invariants of the quotient.** Let `1 → N → G → Q → 1` be exact
with `Q` geometrically reductive. Let `m` be an `N`-fixed vector of a representation `M` of `G`, and
let `ψ` be a functional on `M` with `(ψ ⊗ id) (coact m) = ψ m ⊗ 1`. For some `e > 0`, there is a
`G`-invariant polynomial of degree `e` in the `N`-fixed vectors with value `(ψ m) ^ e` at `ψ`. -/
theorem exists_lift_eq_apply_pow (h : IsShortExact p i) (hQ : IsGeometricallyReductive k Q)
    {M : Type w} [AddCommGroup M] [Module k M] [Comodule k G M] {ψ : Module.Dual k M}
    (m : h.fixedSubcomodule M)
    (hm : ψ.rTensor G (Comodule.coact (R := k) (C := G) (m : M)) = ψ m ⊗ₜ[k] 1) :
    ∃ e > 0, ∃ E ∈ ComoduleAlgebra.coinvariants k G (SymmetricAlgebra k (h.fixedSubcomodule M)),
      E ∈ SymmetricAlgebra.homogeneousSubmodule k (h.fixedSubcomodule M) e ∧
        SymmetricAlgebra.lift (ψ ∘ₗ SMulMemClass.subtype (h.fixedSubcomodule M)) E = ψ m ^ e := by
  obtain ⟨σ, hσ, -⟩ := h.existsUnique_comoduleFactor (M := M)
  have hσ' : Comodule.Corestrict p.hom.toCoalgHom =
      (inferInstance : Comodule k G (h.fixedSubcomodule M)) := by
    refine Comodule.ext ?_
    rw [Comodule.corestrict_coact, Comodule.corestrictCoact_eq_lTensor, ← hσ]
  obtain ⟨e, he, E, hE, hEe, hE0⟩ := hQ.exists_lift_eq_apply_pow (m := m)
    (ψ := ψ ∘ₗ SMulMemClass.subtype (h.fixedSubcomodule M)) <| by
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := k) p.hom.toCoalgHom.toLinearMap
        h.faithfullyFlat.injective
      rw [LinearMap.lTensor_rTensor_comm, ← LinearMap.comp_apply (LinearMap.lTensor _ _), hσ,
        LinearMap.rTensor_comp_apply, Subcomodule.subtype_rTensor_coact, hm]
      simp
  refine ⟨e, he, E, ?_, hEe, hE0⟩
  have hE' := p.hom.coinvariants_le_coinvariants_corestrict hE
  rwa [← p.hom.symmetricAlgebra_corestrict, hσ'] at hE'

/-- **An extension of geometrically reductive groups is geometrically reductive.** If
`1 → N → G → Q → 1` is a short exact sequence of affine groups over a field, and `Q` and `N` are
geometrically reductive, then so is `G`. -/
theorem _root_.TauCeti.Bialgebra.IsGeometricallyReductive.of_isShortExact (h : IsShortExact p i)
    (hQ : IsGeometricallyReductive k Q) (hN : IsGeometricallyReductive k N) :
    IsGeometricallyReductive k G := by
  refine isGeometricallyReductive_iff_exists_lift_ne_algebraMapInv.2 fun V _ _ _ _ φ h0 hφ ↦ ?_
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  -- An `N`-invariant `F` of degree `d > 0` that does not vanish at `φ`.
  obtain ⟨d, hd, F, hF, hF0⟩ := h.exists_mem_fixedSubcomodule hN h0 hφ
  let D := homogeneousSubcomodule G V d
  let ψ : Module.Dual k D := (SymmetricAlgebra.lift φ).toLinearMap ∘ₗ SMulMemClass.subtype D
  obtain ⟨e, he, E, hE, hEe, hE0⟩ := h.exists_lift_eq_apply_pow hQ (ψ := ψ) ⟨F, hF⟩ (by
    rw [LinearMap.rTensor_comp_apply, Subcomodule.subtype_rTensor_coact,
      AlgHom.rTensor_toLinearMap_apply]
    exact rTensor_lift_coact hφ (F : SymmetricAlgebra k V))
  let j : Comodule.Hom k G (h.fixedSubcomodule D) (SymmetricAlgebra k V) :=
    D.subtype.comp (h.fixedSubcomodule D).subtype
  refine ⟨SymmetricAlgebra.lift j.toLinearMap E, lift_mem_coinvariants j hE, ?_⟩
  have h1 : (SymmetricAlgebra.lift φ).comp (SymmetricAlgebra.lift j.toLinearMap) =
      SymmetricAlgebra.lift (ψ ∘ₗ SMulMemClass.subtype (h.fixedSubcomodule D)) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by simp [ψ, j])
  have h2 : SymmetricAlgebra.algebraMapInv.comp (SymmetricAlgebra.lift j.toLinearMap) =
      (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra k (h.fixedSubcomodule D) →ₐ[k] k) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by
      simpa [j, SymmetricAlgebra.algebraMapInv_ι] using
        SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp
          (HomogeneousIdeal.mem_irrelevant_of_mem _ hd (x : D).property))
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, h1, h2, hE0,
    SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp
      (HomogeneousIdeal.mem_irrelevant_of_mem _ he hEe)]
  exact pow_ne_zero _ hF0

end TauCeti.CommHopfAlgCat.IsShortExact

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

variable {k : Type u} [Field k] {Q G N : _root_.CommHopfAlgCat.{u} k} {p : Q ⟶ G} {i : G ⟶ N}

/-- In a short exact sequence `1 → N → G → Q → 1`, the subgroup `N` is geometrically reductive if
`G` is. -/
theorem isGeometricallyReductive_subgroup (h : IsShortExact p i)
    (hG : IsGeometricallyReductive k G) : IsGeometricallyReductive k N :=
  h.kernelIso.inv.hom.isGeometricallyReductive_of_injective
    (CommHopfAlgCat.ofIso h.kernelIso.symm).injective
    ((isNormal_kernelHopfIdeal p).isGeometricallyReductive_quotient hG)

/-- **Geometric reductivity in a short exact sequence.** If `1 → N → G → Q → 1` is a short exact
sequence of affine groups over a field, then `G` is geometrically reductive exactly when `Q` and `N`
are. -/
theorem isGeometricallyReductive_iff (h : IsShortExact p i) :
    IsGeometricallyReductive k G ↔ IsGeometricallyReductive k Q ∧ IsGeometricallyReductive k N :=
  ⟨fun hG ↦ ⟨h.isGeometricallyReductive_quotient hG, h.isGeometricallyReductive_subgroup hG⟩,
    fun hQN ↦ IsGeometricallyReductive.of_isShortExact h hQN.1 hQN.2⟩

/-- If the quotient `Q` in a short exact sequence `1 → N → G → Q → 1` is a finite group scheme, then
`G` is geometrically reductive exactly when `N` is. -/
theorem isGeometricallyReductive_iff_of_moduleFinite [Module.Finite k Q] (h : IsShortExact p i) :
    IsGeometricallyReductive k G ↔ IsGeometricallyReductive k N := by
  rw [h.isGeometricallyReductive_iff, and_iff_right (.of_moduleFinite k Q)]

end TauCeti.CommHopfAlgCat.IsShortExact

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- Let `N` be the normal closed subgroup of an affine group `G` over a field that a normal Hopf
ideal `I` cuts out, and let the algebra of functions on `G/N` be finite-dimensional. Then `G` is
geometrically reductive exactly when `N` is. -/
theorem HopfIdeal.IsNormal.isGeometricallyReductive_iff_of_moduleFinite
    {H : _root_.CommHopfAlgCat.{u} k} {I : HopfIdeal k H} [Module.Finite k I.coinvariants]
    (hI : I.IsNormal) :
    IsGeometricallyReductive k H ↔ IsGeometricallyReductive k (H ⧸ I.toIdeal) :=
  have : Module.Finite k (CommHopfAlgCat.coinvariants hI) := ‹_›
  (CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient
    hI).isGeometricallyReductive_iff_of_moduleFinite

/-- **Geometric reductivity depends only on the identity component.** An affine group of finite type
over a field is geometrically reductive exactly when its identity component is. -/
theorem FiniteTypeCommHopfAlgCat.isGeometricallyReductive_iff_identityComponent
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    IsGeometricallyReductive k H ↔ IsGeometricallyReductive k
      (H ⧸ (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal) := by
  have := moduleFinite_coinvariants_of_le_identityComponentHopfIdeal H _ le_rfl
  exact (isNormal_identityComponentHopfIdeal H).isGeometricallyReductive_iff_of_moduleFinite

/-- A semidirect product `N ⋊ Q` of affine groups over a field is geometrically reductive exactly
when `Q` and `N` are. -/
theorem GrpObj.Action.isGeometricallyReductive_coordinateHopfAlgebra_iff
    {H K : _root_.CommHopfAlgCat.{u} k}
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    IsGeometricallyReductive k A.coordinateHopfAlgebra ↔
      IsGeometricallyReductive k K ∧ IsGeometricallyReductive k H :=
  A.isShortExact_coordinateRightHom_coordinateInl.isGeometricallyReductive_iff

end TauCeti
