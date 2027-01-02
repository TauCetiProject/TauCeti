/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.AlgebraicGroup.Representation.Fixed
public import TauCeti.Algebra.AlgebraicGroup.Representation.LieStable
public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Basic
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Representations of a connected algebraic group and of its Lie algebra

Let `H` be the coordinate Hopf algebra of an affine algebraic group over an algebraically closed
field `k`, reduced and of finite type; let `e : G ≃* (H →ₐ[k] k)` identify a group `G` with its
group of points, and let `τ` identify a Lie algebra `L` with its tangent Lie algebra. A
representation `ρ` of `G` with coefficients in the coordinate functions is integrated by a unique
comodule, and differentiating that comodule gives a representation of `L` on the same space, the
**differential** `Representation.HasCoefficientsIn.differential`. It satisfies the Leibniz rule on
tensor products and the usual formulas on duals and on spaces of linear maps.

When the group is connected and `k` has characteristic zero, the differential determines `ρ` up to
the comparisons proved here: the subspaces stable under `G` are those stable under `L`, the vectors
fixed by `G` are those killed by `L`, and the linear maps commuting with `G` are those commuting
with `L`. Hence `ρ` is irreducible exactly when its differential is, and two representations of `G`
are equivalent exactly when their differentials are.

Both hypotheses are needed. The sign character of the disconnected group `{±1}` and the trivial
character have the same differential, and in characteristic `p` so do the characters `z ↦ zᵖ` and
`1` of the multiplicative group, which is connected.

## Main definitions

* `Representation.HasCoefficientsIn.differential`: the differential.
* `Representation.HasCoefficientsIn.subrepresentationOrderIso`: subrepresentations are Lie
  submodules.
* `Representation.HasCoefficientsIn.intertwiningMapEquiv`: intertwiners are morphisms of Lie
  modules.
* `Representation.HasCoefficientsIn.equivLieModuleEquiv`: equivalences of representations are
  isomorphisms of Lie modules.

## Main results

* `Representation.HasCoefficientsIn.differential_tprod`,
  `Representation.HasCoefficientsIn.differential_dual_apply` and
  `Representation.HasCoefficientsIn.differential_linHom_apply`: the differentials of tensor
  products, duals and spaces of linear maps.
* `Representation.HasCoefficientsIn.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential`,
  `Representation.HasCoefficientsIn.mem_invariants_iff_forall_differential_apply_eq_zero` and
  `Representation.HasCoefficientsIn.isIntertwiningMap_iff_forall_map_differential`: the comparisons
  of stable subspaces, fixed vectors and intertwiners.
* `Representation.HasCoefficientsIn.isIrreducible_iff_isIrreducible_differential`: the comparison
  of irreducibility.

## References

* J. S. Milne, *Algebraic Groups* (2022), Proposition 10.31 (stable subspaces) and Theorem 3.23
  (reducedness in characteristic zero).
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open TauCeti TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Representation.HasCoefficientsIn

open TauCeti.HopfAlgebra

variable {k G H L : Type*} [Field k] [IsAlgClosed k] [Group G] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] {e : G ≃* WithConv (H →ₐ[k] k)}
  [LieRing L] [LieAlgebra k L]
  {W V U : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U]
  {ρ : Representation k G W} {σ : Representation k G V} {π : Representation k G U}

section Differential

/-- **The differential of a representation of the group of points**: the representation of the Lie
algebra `L` obtained by differentiating the comodule of `ρ` at the identity, where `τ` identifies
`L` with the tangent Lie algebra of the group. -/
noncomputable def differential (hρ : ρ.HasCoefficientsIn (pointFunctions e))
    (τ : L ≃ₗ⁅k⁆ Derivation k H (Bialgebra.CounitAlgebra k H k)) : L →ₗ⁅k⁆ Module.End k W :=
  letI := hρ.comodule
  (Comodule.differential (R := k) (H := H) (M := W)).comp τ.toLieHom

variable (hρ : ρ.HasCoefficientsIn (pointFunctions e))
  (hσ : σ.HasCoefficientsIn (pointFunctions e))
  (τ : L ≃ₗ⁅k⁆ Derivation k H (Bialgebra.CounitAlgebra k H k))

/-- An element of `L` acts through the differential as the tangent vector it names acts on the
comodule of the representation. -/
theorem differential_apply (X : L) :
    letI := hρ.comodule
    hρ.differential τ X = Comodule.differential (R := k) (H := H) (M := W) (τ X) :=
  (rfl)

/-- The differential may be computed from any comodule that integrates the representation. -/
theorem differential_apply_of_comodule [c : Comodule k H W]
    (hc : ∀ g, Comodule.basePointsRepresentation (H := H) W (e g) = ρ g) (X : L) :
    hρ.differential τ X = Comodule.differential (R := k) (H := H) (M := W) (τ X) := by
  obtain rfl := hρ.eq_comodule c hc
  exact hρ.differential_apply τ X

/-- **Matrix entries of the differential are derivatives of matrix entries**: if an element `x` of
`H` takes the value `f (ρ g w)` at the point `e g`, for each `g`, then `f (dρ X w)` is the value at
`x` of the tangent vector named by `X`. -/
theorem apply_differential_apply_eq (f : Module.Dual k W) (w : W) {x : H}
    (hx : ∀ g, (e g).ofConv x = f (ρ g w)) (X : L) :
    f (hρ.differential τ X w) = Bialgebra.CounitAlgebra.algEquivSelf k H k (τ X x) := by
  let _ := hρ.comodule
  have hfx : x = Comodule.matrixCoefficient (R := k) (C := H) f w := by
    refine eq_of_forall_algHom_apply_eq (k := k) (K := k) fun p ↦ ?_
    obtain ⟨g, hg⟩ := e.surjective (WithConv.toConv p)
    have hp : p = (e g).ofConv := by rw [hg, WithConv.ofConv_toConv]
    rw [hp, hx, Comodule.apply_matrixCoefficient, hρ.basePointsRepresentation_comodule]
  rw [differential_apply, hfx, Derivation.apply_matrixCoefficient]

/-- An intertwiner of two representations commutes with their differentials. No hypothesis on the
characteristic or on connectedness is needed for this direction. -/
theorem map_differential {f : W →ₗ[k] V} (hf : IsIntertwiningMap ρ σ f) (X : L) (w : W) :
    f (hρ.differential τ X w) = hσ.differential τ X (f w) := by
  let _ := hρ.comodule
  let _ := hσ.comodule
  rw [differential_apply, differential_apply]
  exact Comodule.Hom.map_differential ⟨f, (hρ.isIntertwiningMap_iff_map_coact hσ f).mp hf⟩ _ w

/-- **The differential of a tensor product** is `d(ρ ⊗ σ) X = dρ X ⊗ 1 + 1 ⊗ dσ X`. -/
theorem differential_tprod (X : L) :
    (hρ.tprod hσ).differential τ X =
      (hρ.differential τ X).rTensor V + (hσ.differential τ X).lTensor W := by
  let _ := hρ.comodule
  let _ := hσ.comodule
  rw [differential_apply, comodule_tprod, Comodule.differential_tensor, differential_apply,
    differential_apply]

/-- **The Leibniz rule**: `d(ρ ⊗ σ) X (w ⊗ v) = dρ X w ⊗ v + w ⊗ dσ X v`. -/
@[simp]
theorem differential_tprod_tmul (X : L) (w : W) (v : V) :
    (hρ.tprod hσ).differential τ X (w ⊗ₜ v) =
      hρ.differential τ X w ⊗ₜ v + w ⊗ₜ hσ.differential τ X v := by
  rw [differential_tprod, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

/-- **The differential of a dual representation** is `(dρ* X φ)(w) = -φ(dρ X w)`. -/
@[simp]
theorem differential_dual_apply (X : L) (φ : Module.Dual k W) (w : W) :
    (hρ.dual fun _ ↦ comp_inv_mem_pointFunctions).differential τ X φ w =
      -φ (hρ.differential τ X w) := by
  let _ := hρ.comodule
  have := hρ.finite
  rw [differential_apply, comodule_dual, Comodule.differential_dual_apply, differential_apply]

/-- **The differential of a space of linear maps** is `T ↦ dσ X ∘ T - T ∘ dρ X`. -/
@[simp]
theorem differential_linHom_apply (X : L) (T : W →ₗ[k] V) :
    (hρ.linHom hσ fun _ ↦ comp_inv_mem_pointFunctions).differential τ X T =
      hσ.differential τ X ∘ₗ T - T ∘ₗ hρ.differential τ X := by
  have := hρ.finite
  have hρ' := hρ.dual fun _ ↦ comp_inv_mem_pointFunctions
  obtain ⟨t, rfl⟩ := (dualTensorHom_bijective (R := k) (M := W) (N := V)).surjective T
  have hdual : hρ'.differential τ X = (-hρ.differential τ X).dualMap :=
    LinearMap.ext fun φ ↦ LinearMap.ext fun w ↦ by
      rw [hρ.differential_dual_apply τ, LinearMap.dualMap_apply, LinearMap.neg_apply, map_neg]
  have hl := LinearMap.congr_fun (dualTensorHom_comp_lTensor (M := W) (hσ.differential τ X)) t
  have hr := LinearMap.congr_fun
    (dualTensorHom_comp_rTensor_dualMap (P := V) (-hρ.differential τ X)) t
  rw [LinearMap.comp_apply] at hl hr
  refine ((hρ'.tprod hσ).map_differential (hρ.linHom hσ fun _ ↦ comp_inv_mem_pointFunctions) τ
    ⟨(Representation.Equiv.dualTensorHom ρ σ).toIntertwiningMap.isIntertwining⟩ X t).symm.trans ?_
  rw [differential_tprod hρ' hσ, hdual, LinearMap.add_apply, map_add, hl, hr]
  ext w
  simp [sub_eq_neg_add]

end Differential

section Connected

variable [CharZero k] (hρ : ρ.HasCoefficientsIn (pointFunctions e))
  (hσ : σ.HasCoefficientsIn (pointFunctions e))
  (τ : L ≃ₗ⁅k⁆ Derivation k H (Bialgebra.CounitAlgebra k H k))
  (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- **Stable subspaces.** For a connected group in characteristic zero, a subspace is preserved by
each `ρ g` exactly when it is preserved by each `dρ X`. -/
theorem mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential (S : Submodule k W) :
    S ∈ ρ.invtSubmodule ↔ ∀ X, S ∈ Module.End.invtSubmodule (hρ.differential τ X) := by
  let _ := hρ.comodule
  -- The cited theorem is stated for bundled Hopf algebras. The carrier of `CommHopfAlgCat.of k H`
  -- is `H` by definition, so the comodule of `ρ` is also a comodule over it.
  let _ : Comodule k (CommHopfAlgCat.of k H) W := hρ.comodule
  rw [hρ.mem_invtSubmodule_iff_exists_subcomodule]
  simp only [Module.End.mem_invtSubmodule, differential_apply]
  exact (S.exists_subcomodule_iff_forall_differential_mem_of_geometricallyConnected hH).trans
    τ.surjective.forall

/-- **Fixed vectors.** For a connected group in characteristic zero, a vector is fixed by each
`ρ g` exactly when each `dρ X` sends it to zero. -/
theorem mem_invariants_iff_forall_differential_apply_eq_zero (w : W) :
    w ∈ ρ.invariants ↔ ∀ X, hρ.differential τ X w = 0 := by
  let _ := hρ.comodule
  -- The cited theorem is stated for bundled Hopf algebras. The carrier of `CommHopfAlgCat.of k H`
  -- is `H` by definition, so the comodule of `ρ` is also a comodule over it.
  let _ : Comodule k (CommHopfAlgCat.of k H) W := hρ.comodule
  rw [hρ.mem_invariants_iff_coact_eq]
  simp only [differential_apply]
  exact (Comodule.coact_eq_tmul_one_iff_forall_differential_eq_zero_of_geometricallyConnected hH
    w).trans τ.surjective.forall

/-- **Intertwiners.** For a connected group in characteristic zero, a linear map commutes with the
actions of `G` exactly when it commutes with their differentials. -/
theorem isIntertwiningMap_iff_forall_map_differential (f : W →ₗ[k] V) :
    IsIntertwiningMap ρ σ f ↔
      ∀ X w, f (hρ.differential τ X w) = hσ.differential τ X (f w) := by
  let _ := hρ.comodule
  let _ := hσ.comodule
  -- The cited theorem is stated for bundled Hopf algebras. The carrier of `CommHopfAlgCat.of k H`
  -- is `H` by definition, so the comodules of `ρ` and `σ` are also comodules over it.
  let _ : Comodule k (CommHopfAlgCat.of k H) W := hρ.comodule
  let _ : Comodule k (CommHopfAlgCat.of k H) V := hσ.comodule
  rw [hρ.isIntertwiningMap_iff_map_coact hσ]
  simp only [differential_apply]
  exact (f.map_coact_iff_map_differential_of_geometricallyConnected hH).trans
    τ.surjective.forall

/-- **Subrepresentations are Lie submodules**: for a connected group in characteristic zero, a
subrepresentation and the Lie submodule with the same underlying subspace correspond. -/
noncomputable def subrepresentationOrderIso :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    Subrepresentation ρ ≃o LieSubmodule k L W :=
  letI := LieRingModule.compLieHom W (hρ.differential τ)
  { toFun S := ⟨S.toSubmodule, fun {X} _ hw ↦
      (hρ.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential τ hH _).mp
        ((mem_invtSubmodule ρ).mpr fun g _ hw ↦ S.apply_mem_toSubmodule g hw) X hw⟩
    invFun N := ⟨N.toSubmodule, fun g _ hw ↦ (mem_invtSubmodule ρ).mp
      ((hρ.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential τ hH _).mpr
        fun X _ hw ↦ N.lie_mem (x := X) hw) g hw⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }

/-- The Lie submodule of a subrepresentation has the same underlying subspace. -/
@[simp]
theorem subrepresentationOrderIso_toSubmodule (S : Subrepresentation ρ) :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    (hρ.subrepresentationOrderIso τ hH S).toSubmodule = S.toSubmodule :=
  (rfl)

/-- The subrepresentation of a Lie submodule has the same underlying subspace. -/
@[simp]
theorem subrepresentationOrderIso_symm_toSubmodule
    (N : letI := LieRingModule.compLieHom W (hρ.differential τ); LieSubmodule k L W) :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    ((hρ.subrepresentationOrderIso τ hH).symm N).toSubmodule = N.toSubmodule :=
  (rfl)

/-- **Irreducibility**: for a connected group in characteristic zero, a representation is
irreducible exactly when its differential is. -/
theorem isIrreducible_iff_isIrreducible_differential :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    ρ.IsIrreducible ↔ LieModule.IsIrreducible k L W :=
  letI := LieRingModule.compLieHom W (hρ.differential τ)
  (hρ.subrepresentationOrderIso τ hH).isSimpleOrder_iff

/-- **Intertwiners are morphisms of Lie modules**: for a connected group in characteristic zero,
the linear equivalence between the intertwiners of two representations and the morphisms between
the Lie modules given by their differentials. It retains the underlying linear map. -/
noncomputable def intertwiningMapEquiv :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    letI := LieRingModule.compLieHom V (hσ.differential τ)
    haveI := LieModule.compLieHom V (hσ.differential τ)
    IntertwiningMap ρ σ ≃ₗ[k] (W →ₗ⁅k,L⁆ V) :=
  letI := LieRingModule.compLieHom W (hρ.differential τ)
  letI := LieRingModule.compLieHom V (hσ.differential τ)
  haveI := LieModule.compLieHom V (hσ.differential τ)
  { toFun f := { f.toLinearMap with
      map_lie' := fun {X w} ↦ hρ.map_differential hσ τ ⟨f.isIntertwining⟩ X w }
    invFun f := (f : W →ₗ[k] V).intertwiningMap_of_isIntertwiningMap ρ σ
      ((hρ.isIntertwiningMap_iff_forall_map_differential hσ τ hH f).mpr
        fun X w ↦ f.map_lie X w).isIntertwining
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl }

/-- The Lie module morphism of an intertwiner is the same linear map. -/
@[simp]
theorem intertwiningMapEquiv_apply (f : IntertwiningMap ρ σ) (w : W) :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    letI := LieRingModule.compLieHom V (hσ.differential τ)
    hρ.intertwiningMapEquiv hσ τ hH f w = f w :=
  (rfl)

/-- The intertwiner of a Lie module morphism is the same linear map. -/
@[simp]
theorem intertwiningMapEquiv_symm_apply
    (f : letI := LieRingModule.compLieHom W (hρ.differential τ)
      letI := LieRingModule.compLieHom V (hσ.differential τ)
      W →ₗ⁅k,L⁆ V) (w : W) :
    (hρ.intertwiningMapEquiv hσ τ hH).symm f w = f w :=
  (rfl)

/-- The identity intertwiner corresponds to the identity of the Lie module. -/
@[simp]
theorem intertwiningMapEquiv_id :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    hρ.intertwiningMapEquiv hρ τ hH (.id ρ) = LieModuleHom.id :=
  (rfl)

/-- Composition of intertwiners corresponds to composition of Lie module morphisms. -/
@[simp]
theorem intertwiningMapEquiv_comp (hπ : π.HasCoefficientsIn (pointFunctions e))
    (g : IntertwiningMap σ π) (f : IntertwiningMap ρ σ) :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    letI := LieRingModule.compLieHom V (hσ.differential τ)
    letI := LieRingModule.compLieHom U (hπ.differential τ)
    hρ.intertwiningMapEquiv hπ τ hH (g.comp f) =
      (hσ.intertwiningMapEquiv hπ τ hH g).comp (hρ.intertwiningMapEquiv hσ τ hH f) :=
  (rfl)

/-- **Equivalences of representations are isomorphisms of Lie modules**: for a connected group in
characteristic zero, the equivalences between two representations correspond to the isomorphisms
between the Lie modules given by their differentials, with the same underlying linear map. -/
noncomputable def equivLieModuleEquiv :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    letI := LieRingModule.compLieHom V (hσ.differential τ)
    ρ.Equiv σ ≃ (W ≃ₗ⁅k,L⁆ V) :=
  letI := LieRingModule.compLieHom W (hρ.differential τ)
  letI := LieRingModule.compLieHom V (hσ.differential τ)
  { toFun φ := { φ.toLinearEquiv with
      map_lie' := fun {X w} ↦
        hρ.map_differential hσ τ ⟨φ.toIntertwiningMap.isIntertwining⟩ X w }
    invFun φ := .mk φ.toLinearEquiv fun g ↦ LinearMap.ext fun w ↦
      ((hρ.isIntertwiningMap_iff_forall_map_differential hσ τ hH
        φ.toLinearEquiv.toLinearMap).mpr fun X w ↦ φ.map_lie X w).isIntertwining g w
    left_inv _ := rfl
    right_inv _ := rfl }

/-- The Lie module isomorphism of an equivalence of representations is the same map. -/
@[simp]
theorem equivLieModuleEquiv_apply (φ : ρ.Equiv σ) (w : W) :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    letI := LieRingModule.compLieHom V (hσ.differential τ)
    hρ.equivLieModuleEquiv hσ τ hH φ w = φ w :=
  (rfl)

/-- The equivalence of representations of a Lie module isomorphism is the same map. -/
@[simp]
theorem equivLieModuleEquiv_symm_apply
    (φ : letI := LieRingModule.compLieHom W (hρ.differential τ)
      letI := LieRingModule.compLieHom V (hσ.differential τ)
      W ≃ₗ⁅k,L⁆ V) (w : W) :
    (hρ.equivLieModuleEquiv hσ τ hH).symm φ w = φ w :=
  (rfl)

/-- The identity equivalence corresponds to the identity isomorphism of the Lie module. -/
@[simp]
theorem equivLieModuleEquiv_refl :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    hρ.equivLieModuleEquiv hρ τ hH (.refl ρ) = LieModuleEquiv.refl :=
  (rfl)

/-- Composition of equivalences of representations corresponds to composition of Lie module
isomorphisms. -/
@[simp]
theorem equivLieModuleEquiv_trans (hπ : π.HasCoefficientsIn (pointFunctions e))
    (φ : ρ.Equiv σ) (ψ : σ.Equiv π) :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    letI := LieRingModule.compLieHom V (hσ.differential τ)
    letI := LieRingModule.compLieHom U (hπ.differential τ)
    hρ.equivLieModuleEquiv hπ τ hH (φ.trans ψ) =
      (hρ.equivLieModuleEquiv hσ τ hH φ).trans (hσ.equivLieModuleEquiv hπ τ hH ψ) :=
  (rfl)

/-- Inverse equivalences of representations correspond to inverse Lie module isomorphisms. -/
@[simp]
theorem equivLieModuleEquiv_symm (φ : ρ.Equiv σ) :
    letI := LieRingModule.compLieHom W (hρ.differential τ)
    letI := LieRingModule.compLieHom V (hσ.differential τ)
    hσ.equivLieModuleEquiv hρ τ hH φ.symm = (hρ.equivLieModuleEquiv hσ τ hH φ).symm :=
  (rfl)

end Connected

end Representation.HasCoefficientsIn
