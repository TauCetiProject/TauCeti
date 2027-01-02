/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Chain
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.MapAlgHom
import TauCeti.LinearAlgebra.Span.Semilinear
import TauCeti.RingTheory.Flat.EffectiveDescent

/-!
# Faithfully flat descent for chains of modules

Let `R` be an `O`-algebra, `S` a commutative `R`-algebra and `P` a periodic system of modules over
`R`, for an EL datum `(B, V, O_B, 𝓛)`. An automorphism `g` of `(S ⊗ S) ⊗ P` which satisfies the
cocycle condition over `S ⊗ S ⊗ S` is a descent datum on `S ⊗ P`. If `S` is flat over `R`, it is
effective: the vectors `x` of `S ⊗ P_Λ` with `g (x ⊗ 1) = 1 ⊗ x` form a periodic system `Q` over
`R`, with `S ⊗ Q ≃ S ⊗ P`.

The conditions which define a chain of modules of type `𝓛` descend as well: if `S` is faithfully
flat over `R` and `S ⊗ P` is a chain, then so is `P`, if the lattices are finitely presented over
`O`, for instance if `O` is noetherian. This uses that being locally isomorphic descends for
representations of a monoid by finitely many operators up to linear combinations. Here the
operators come from `O_B`, which is finite over `O`.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem.Iso.IsCocycle g`: the cocycle condition.
* `TauCeti.ELDatum.PeriodicSystem.descend g`: the descended periodic system, with its inclusion
  `TauCeti.ELDatum.PeriodicSystem.descendVal g Λ` into `S ⊗ P_Λ`.
* `TauCeti.ELDatum.PeriodicSystem.descendIso hg`: the isomorphism `S ⊗ descend g ≃ S ⊗ P`, for `S`
  flat over `R`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.mapAlgHom_includeLeft_descendIso_trans`: the isomorphism
  `descendIso hg` identifies the descent datum `g` with the canonical one of `S ⊗ descend g`.
* `TauCeti.ELDatum.PeriodicSystem.IsLocallyStandard.of_baseChange`: descent of the local conditions
  on a chain.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé VIII, Théorème 1.1.
* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.11 and
  Proposition A.4.
-/

public section

noncomputable section

open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight lmul')

universe u v v' w

namespace TauCeti.ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]
  {S : Type v} [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S]
  {P : PeriodicSystem.{u, w} D R}

section Cocycle

/-- The cocycle condition for an automorphism `g` of `(S ⊗ S) ⊗ P`: the equation
`g₂₃ ∘ g₁₂ = g₁₃` over `S ⊗ S ⊗ S`, where `gᵢⱼ` is the extension of scalars of `g` along the map
`S ⊗ S → S ⊗ S ⊗ S` into the `i`-th and `j`-th factors. -/
def Iso.IsCocycle (g : (P.baseChange (S ⊗[R] S)).Iso (P.baseChange (S ⊗[R] S))) : Prop :=
  g.mapAlgHom (includeRight : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)) *
      g.mapAlgHom (Algebra.TensorProduct.map (.id R S) (includeLeft : S →ₐ[R] S ⊗[R] S)) =
    g.mapAlgHom (Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S))

variable {g : (P.baseChange (S ⊗[R] S)).Iso (P.baseChange (S ⊗[R] S))}

/-- The definition of `Iso.IsCocycle`. -/
theorem Iso.isCocycle_iff : g.IsCocycle ↔
    g.mapAlgHom (includeRight : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)) *
        g.mapAlgHom (Algebra.TensorProduct.map (.id R S) (includeLeft : S →ₐ[R] S ⊗[R] S)) =
      g.mapAlgHom (Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S)) :=
  Iff.rfl

/-- A cocycle is trivial over the diagonal `S ⊗ S → S`. -/
theorem Iso.IsCocycle.mapAlgHom_lmul' (hg : g.IsCocycle) : g.mapAlgHom (lmul' R) = 1 := by
  -- Extend the cocycle condition along the multiplication `S ⊗ S ⊗ S → S`.
  let μ : S ⊗[R] (S ⊗[R] S) →ₐ[R] S :=
    (lmul' R).comp (Algebra.TensorProduct.map (.id R S) (lmul' R))
  have h := congrArg (Iso.mapAlgHom μ) hg
  have h₂₃ : μ.comp includeRight = lmul' R := by ext <;> simp [μ]
  have h₁₂ : μ.comp (Algebra.TensorProduct.map (.id R S) includeLeft) = lmul' R := by
    ext <;> simp [μ]
  have h₁₃ : μ.comp (Algebra.TensorProduct.map (.id R S) includeRight) = lmul' R := by
    ext <;> simp [μ]
  rw [Iso.mapAlgHom_mul, Iso.mapAlgHom_mapAlgHom, Iso.mapAlgHom_mapAlgHom, Iso.mapAlgHom_mapAlgHom,
    h₂₃, h₁₂, h₁₃] at h
  exact mul_eq_left.mp h

end Cocycle

section Descend

/-- The linear endomorphism of `T ⊗ P_Λ` underlying an automorphism of `T ⊗ P`. -/
private def componentₗ {T : Type v'} [CommRing T] [Algebra O T] [Algebra R T] [IsScalarTower O R T]
    (g : (P.baseChange T).Iso (P.baseChange T)) (Λ : D.Lattice) :
    T ⊗[R] P.obj Λ →ₗ[T] T ⊗[R] P.obj Λ := (g.equiv Λ).toLinearMap

private theorem componentₗ_apply {T : Type v'} [CommRing T] [Algebra O T] [Algebra R T]
    [IsScalarTower O R T] (g : (P.baseChange T).Iso (P.baseChange T)) (Λ : D.Lattice)
    (x : (P.baseChange T).obj Λ) : componentₗ g Λ x = g.equiv Λ x :=
  rfl

-- The module `(P.baseChange T).obj Λ` is `T ⊗[R] P.obj Λ` by definition (`baseChange_obj`). In the
-- next lemmas the vectors lie in the tensor product, so the equations for `Iso.equiv` are composed
-- with `componentₗ_apply`, not rewritten.
private theorem componentₗ_one {T : Type v'} [CommRing T] [Algebra O T] [Algebra R T]
    [IsScalarTower O R T] (Λ : D.Lattice) (x : T ⊗[R] P.obj Λ) :
    componentₗ (1 : (P.baseChange T).Iso (P.baseChange T)) Λ x = x :=
  (componentₗ_apply _ Λ x).trans (Iso.one_equiv_apply (P := P.baseChange T) Λ x)

private theorem componentₗ_mul {T : Type v'} [CommRing T] [Algebra O T] [Algebra R T]
    [IsScalarTower O R T] (g g' : (P.baseChange T).Iso (P.baseChange T)) (Λ : D.Lattice)
    (x : T ⊗[R] P.obj Λ) :
    componentₗ (g * g') Λ x = componentₗ g Λ (componentₗ g' Λ x) :=
  (componentₗ_apply _ Λ x).trans <| (Iso.mul_equiv_apply g g' Λ x).trans <|
    (congrArg _ (componentₗ_apply g' Λ x).symm).trans (componentₗ_apply g Λ _).symm

private theorem componentₗ_rTensor {T : Type v'} [CommRing T] [Algebra O T] [Algebra R T]
    [IsScalarTower O R T] (g : (P.baseChange S).Iso (P.baseChange S)) (f : S →ₐ[R] T)
    (Λ : D.Lattice) (x : S ⊗[R] P.obj Λ) :
    componentₗ (g.mapAlgHom f) Λ (f.toLinearMap.rTensor _ x) =
      f.toLinearMap.rTensor _ (componentₗ g Λ x) :=
  (componentₗ_apply _ Λ _).trans <| (congrArg _ (P.baseChangeMap_apply f Λ x).symm).trans <|
    (g.mapAlgHom_equiv_baseChangeMap f Λ x).trans <| (P.baseChangeMap_apply f Λ _).trans <|
      congrArg _ (componentₗ_apply g Λ x).symm

variable (g : (P.baseChange (S ⊗[R] S)).Iso (P.baseChange (S ⊗[R] S)))

/-- The vectors `x` of `S ⊗ P_Λ` with `g (x ⊗ 1) = 1 ⊗ x`. -/
private def descendObj (Λ : D.Lattice) : Submodule R (S ⊗[R] P.obj Λ) :=
  LinearMap.eqLocus
    ((componentₗ g Λ).restrictScalars R ∘ₗ
      (includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap.rTensor (P.obj Λ))
    ((includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap.rTensor (P.obj Λ))

variable {g}

private theorem mem_descendObj {Λ : D.Lattice} {x : S ⊗[R] P.obj Λ} : x ∈ descendObj g Λ ↔
    g.equiv Λ (P.baseChangeMap includeLeft Λ x) = P.baseChangeMap includeRight Λ x := by
  rw [descendObj, LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    ← baseChangeMap_apply, ← baseChangeMap_apply, componentₗ_apply]
  -- The two sides differ in the type of `x`, which is `S ⊗[R] P.obj Λ` or `(P.baseChange S).obj Λ`.
  exact Iff.rfl

private theorem isBaseChange_subtype_descendObj [Module.Flat R S] (hg : g.IsCocycle)
    (Λ : D.Lattice) : IsBaseChange S (descendObj g Λ).subtype :=
  Module.Flat.isBaseChange_subtype_eqLocus_of_cocycle _ _ _ _ (componentₗ_rTensor g _ Λ)
    (componentₗ_rTensor g _ Λ) (componentₗ_rTensor g _ Λ)
    (fun x ↦ by rw [← componentₗ_mul, Iso.isCocycle_iff.1 hg])
    fun x ↦ by rw [← componentₗ_rTensor, hg.mapAlgHom_lmul', componentₗ_one]

private theorem action_mem_descendObj {Λ : D.Lattice} (a : D.order) {x : (P.baseChange S).obj Λ}
    (hx : x ∈ descendObj g Λ) : (P.baseChange S).action Λ a x ∈ descendObj g Λ := by
  refine mem_descendObj.2 ?_
  rw [baseChangeMap_action, Iso.equiv_action, mem_descendObj.1 hx, baseChangeMap_action]

private theorem map_mem_descendObj (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    {x : (P.baseChange S).obj Λ} (hx : x ∈ descendObj g Λ) :
    (P.baseChange S).map b h x ∈ descendObj g Λ' := by
  refine mem_descendObj.2 ?_
  rw [baseChangeMap_map, Iso.equiv_map, mem_descendObj.1 hx, baseChangeMap_map]

variable (g)

/-- The restriction to the descended modules of an `S`-linear map between extensions of scalars. -/
private def descendRestrict {Λ Λ' : D.Lattice} (f : S ⊗[R] P.obj Λ →ₗ[S] S ⊗[R] P.obj Λ')
    (hf : ∀ x ∈ descendObj g Λ, f x ∈ descendObj g Λ') : descendObj g Λ →ₗ[R] descendObj g Λ' :=
  (f.restrictScalars R).restrict hf

/-- The action of the order on the descended module at `Λ`. -/
private def descendAction (Λ : D.Lattice) (a : D.order) : Module.End R (descendObj g Λ) :=
  descendRestrict g ((P.baseChange S).action Λ a) fun _ ↦ action_mem_descendObj a

private theorem coe_descendAction {Λ : D.Lattice} (a : D.order) (x : descendObj g Λ) :
    (descendAction g Λ a x).val = (P.baseChange S).action Λ a x.val :=
  rfl

/-- The structure maps between the descended modules. -/
private def descendMap (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') :
    descendObj g Λ →ₗ[R] descendObj g Λ' :=
  descendRestrict g ((P.baseChange S).map b h) fun _ ↦ map_mem_descendObj b h

private theorem coe_descendMap (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    (x : descendObj g Λ) : (descendMap g b h x).val = (P.baseChange S).map b h x.val :=
  rfl

/-- **The descended periodic system** of an automorphism `g` of `(S ⊗ S) ⊗ P`: the vectors `x` of
`S ⊗ P_Λ` with `g (x ⊗ 1) = 1 ⊗ x`, with the structure maps of `S ⊗ P`. -/
def descend : PeriodicSystem.{u, max v w} D R where
  -- By `coe_descendAction` and `coe_descendMap`, every law is the law for `S ⊗ P` at `x.val`. This
  -- vector has type `S ⊗[R] P.obj Λ`, which is `(P.baseChange S).obj Λ` by definition
  -- (`baseChange_obj`), so the equations are composed, not rewritten.
  obj Λ := descendObj g Λ
  action Λ :=
    { toFun := descendAction g Λ
      map_one' := LinearMap.ext fun x ↦ Subtype.ext <| (coe_descendAction ..).trans <|
        LinearMap.congr_fun (_root_.map_one ((P.baseChange S).action Λ)) x.val
      map_mul' a b := LinearMap.ext fun x ↦ Subtype.ext <| (coe_descendAction ..).trans <|
        (LinearMap.congr_fun (map_mul ((P.baseChange S).action Λ) a b) x.val).trans <| .symm <|
          (coe_descendAction ..).trans <|
            congrArg ((P.baseChange S).action Λ a) (coe_descendAction g b x)
      map_zero' := LinearMap.ext fun x ↦ Subtype.ext <| (coe_descendAction ..).trans <|
        LinearMap.congr_fun (_root_.map_zero ((P.baseChange S).action Λ)) x.val
      map_add' a b := LinearMap.ext fun x ↦ Subtype.ext <| (coe_descendAction ..).trans <|
        (LinearMap.congr_fun (map_add ((P.baseChange S).action Λ) a b) x.val).trans <| .symm <|
          congrArg₂ (· + ·) (coe_descendAction g a x) (coe_descendAction g b x) }
  action_algebraMap Λ c x := Subtype.ext <| (coe_descendAction ..).trans <|
    ((P.baseChange S).action_algebraMap Λ c x.val).trans <| by
      rw [IsScalarTower.algebraMap_apply O R S]
      exact algebraMap_smul S _ x.val
  map b _ _ h := descendMap g b h
  map_action b Λ Λ' h a x := Subtype.ext <| (coe_descendMap ..).trans <|
    (congrArg ((P.baseChange S).map b h) (coe_descendAction g a x)).trans <|
      ((P.baseChange S).map_action b h a x.val).trans <| .symm <| (coe_descendAction ..).trans <|
        congrArg ((P.baseChange S).action Λ' _) (coe_descendMap g b h x)
  map_map b c Λ Λ' Λ'' h h' h'' x := Subtype.ext <| (coe_descendMap ..).trans <|
    (congrArg ((P.baseChange S).map c h') (coe_descendMap g b h x)).trans <|
      ((P.baseChange S).map_map b c h h' h'' x.val).trans (coe_descendMap ..).symm
  map_eq_action b a hab Λ h x := Subtype.ext <| (coe_descendMap ..).trans <|
    ((P.baseChange S).map_eq_action b a hab h x.val).trans (coe_descendAction ..).symm

/-- The inclusion of the descended module at `Λ` into `S ⊗ P_Λ`. -/
def descendVal (Λ : D.Lattice) : (descend g).obj Λ →ₛₗ[algebraMap R S] (P.baseChange S).obj Λ where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' r x := (algebraMap_smul S r x.val).symm

theorem descendVal_injective (Λ : D.Lattice) : Function.Injective (descendVal g Λ) :=
  Subtype.val_injective

variable {g} in
/-- A vector of `S ⊗ P_Λ` lies in the descended module exactly when `g (x ⊗ 1) = 1 ⊗ x`. -/
theorem mem_range_descendVal_iff {Λ : D.Lattice} {x : (P.baseChange S).obj Λ} :
    x ∈ Set.range (descendVal g Λ) ↔
      g.equiv Λ (P.baseChangeMap includeLeft Λ x) = P.baseChangeMap includeRight Λ x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ mem_descendObj.1 y.property, fun h ↦ ⟨⟨x, mem_descendObj.2 h⟩, rfl⟩⟩

/-- The descended vectors satisfy `g (x ⊗ 1) = 1 ⊗ x`. -/
@[simp]
theorem equiv_baseChangeMap_includeLeft_descendVal (Λ : D.Lattice) (x : (descend g).obj Λ) :
    g.equiv Λ (P.baseChangeMap includeLeft Λ (descendVal g Λ x)) =
      P.baseChangeMap includeRight Λ (descendVal g Λ x) :=
  mem_range_descendVal_iff.1 ⟨x, rfl⟩

@[simp]
theorem descendVal_action (Λ : D.Lattice) (a : D.order) (x : (descend g).obj Λ) :
    descendVal g Λ ((descend g).action Λ a x) =
      (P.baseChange S).action Λ a (descendVal g Λ x) :=
  (rfl)

@[simp]
theorem descendVal_map (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    (x : (descend g).obj Λ) :
    descendVal g Λ' ((descend g).map b h x) = (P.baseChange S).map b h (descendVal g Λ x) :=
  (rfl)

@[simp]
theorem descendVal_transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (x : (descend g).obj Λ) :
    descendVal g Λ' ((descend g).transition h x) =
      (P.baseChange S).transition h (descendVal g Λ x) := by
  rw [transition_apply, transition_apply, descendVal_map]

@[simp]
theorem descendVal_periodicity (b : D.normalizer) (Λ : D.Lattice) (x : (descend g).obj Λ) :
    descendVal g (b • Λ) ((descend g).periodicity b Λ x) =
      (P.baseChange S).periodicity b Λ (descendVal g Λ x) := by
  rw [periodicity_apply, periodicity_apply, descendVal_map]

variable {g} [Module.Flat R S] (hg : g.IsCocycle)

/-- **Descent data on periodic systems are effective**: if `S` is flat over `R` and `g` is a
cocycle, the inclusions of the descended modules extend to an isomorphism
`S ⊗ descend g ≃ S ⊗ P`. -/
def descendIso : ((descend g).baseChange S).Iso (P.baseChange S) :=
  .ofBijective (.liftBaseChange (descendVal g) (descendVal_action g)
    fun b _ _ h ↦ descendVal_map g b h) fun Λ ↦ by
    have h := isBaseChange_subtype_descendObj hg Λ
    have he : ((Hom.liftBaseChange (descendVal g) (descendVal_action g)
        fun b _ _ h ↦ descendVal_map g b h).hom Λ).toLinearMap =
          (descendObj g Λ).subtype.liftBaseChange S :=
      -- The vector `descendVal g Λ m` is `m.val` by definition. It lies in
      -- `(P.baseChange S).obj Λ`, which is `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`).
      baseChange_linearMap_ext fun m ↦ (Hom.liftBaseChange_hom_tmul _ _ _ Λ 1 m).trans
        ((descendObj g Λ).subtype.liftBaseChange_tmul S 1 m).symm
    exact (congrArg (fun f : _ →ₗ[S] _ ↦ Function.Bijective f) he).mpr h.liftBaseChange_bijective

@[simp]
theorem descendIso_equiv_toBaseChange (Λ : D.Lattice) (x : (descend g).obj Λ) :
    (descendIso hg).equiv Λ ((descend g).toBaseChange S Λ x) = descendVal g Λ x := by
  rw [descendIso, Iso.ofBijective_equiv_apply]
  exact Hom.liftBaseChange_hom_toBaseChange ..

/-- The isomorphism `S ⊗ descend g ≃ S ⊗ P` sends `s ⊗ x` to `s • x`. -/
@[simp]
theorem descendIso_equiv_tmul (Λ : D.Lattice) (s : S) (x : (descend g).obj Λ) :
    (descendIso hg).equiv Λ (s ⊗ₜ[R] x) = s • descendVal g Λ x := by
  rw [descendIso]
  -- The tensor lies in `((descend g).baseChange S).obj Λ` by definition (`baseChange_obj`), so the
  -- equations are composed, not rewritten.
  exact (Iso.ofBijective_equiv_apply ..).trans (Hom.liftBaseChange_hom_tmul ..)

/-- The isomorphism `S ⊗ P ≃ S ⊗ descend g` sends a descended vector `x` to `1 ⊗ x`. -/
@[simp]
theorem descendIso_equiv_symm_descendVal (Λ : D.Lattice) (x : (descend g).obj Λ) :
    ((descendIso hg).equiv Λ).symm (descendVal g Λ x) = (descend g).toBaseChange S Λ x :=
  ((descendIso hg).equiv Λ).injective <| by simp

/-- The isomorphism `φ : S ⊗ descend g ≃ S ⊗ P` identifies `g` with the canonical descent datum:
`g ∘ φ₁ = φ₂`, where `φ₁` and `φ₂` are the two extensions of scalars of `φ` to `S ⊗ S`. -/
theorem mapAlgHom_includeLeft_descendIso_trans :
    ((descendIso hg).mapAlgHom includeLeft).trans g = (descendIso hg).mapAlgHom includeRight :=
  Iso.ext_baseChange fun Λ x ↦ by simp

end Descend

section IsLocallyStandard

/-- The action of the order on `P_Λ` as a semilinear map. -/
private def repₛₗ (P : PeriodicSystem.{u, w} D R) (Λ : D.Lattice) :
    D.order →ₛₗ[algebraMap O R] Module.End R (P.obj Λ) where
  toFun := P.rep Λ
  map_add' a b := by simp only [rep_apply, map_add]
  map_smul' c a := LinearMap.ext fun m ↦ by
    rw [rep_apply, rep_apply, Algebra.smul_def, map_mul, mul_apply_eq_comp, action_algebraMap,
      LinearMap.smul_apply]

private theorem repₛₗ_apply (P : PeriodicSystem.{u, w} D R) (Λ : D.Lattice) (a : D.order) :
    repₛₗ P Λ a = P.rep Λ a :=
  rfl

/-- The action of the order on the cokernel of `P_Λ' → P_Λ` as a semilinear map. -/
private def quotientₛₗ (P : PeriodicSystem.{u, w} D R) {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) :
    D.order →ₛₗ[algebraMap O R] Module.End R (P.obj Λ ⧸ (P.transition h).range.toSubmodule) where
  toFun := P.quotient h
  map_add' a b := Submodule.linearMap_qext _ <| LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.add_apply,
      Subrepresentation.quotient_apply_quotientMk, ← repₛₗ_apply, map_add,
      Submodule.Quotient.mk_add]
  map_smul' c a := Submodule.linearMap_qext _ <| LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply,
      Subrepresentation.quotient_apply_quotientMk, ← repₛₗ_apply, map_smulₛₗ,
      Submodule.Quotient.mk_smul]

/-- **The local conditions on a chain of modules descend along faithfully flat algebras**: if
`S ⊗ P` is locally standard for a faithfully flat `R`-algebra `S`, then so is `P`. The lattices are
assumed to be finitely presented over `O`. -/
theorem IsLocallyStandard.of_baseChange
    [∀ Λ : D.Lattice, Module.FinitePresentation O Λ.toSubmodule] (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] [Module.FaithfullyFlat R S]
    (hP : (P.baseChange S).IsLocallyStandard) : P.IsLocallyStandard := by
  -- The representations of `P.baseChange S` are the base changes of those of `P`
  -- (`baseChange_rep`), and `repₛₗ` and `quotientₛₗ` are `rep` and `quotient` as functions. Both
  -- hold by definition.
  have := D.isMaximalOrder.isOrder.finite
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := O) (M := D.order)
  refine ⟨fun Λ ↦ ?_, fun {Λ' Λ} h ↦ ?_⟩
  · exact .of_baseChange S T.finite_toSet
      (fun a ↦ (repₛₗ P Λ).prodMk_mem_span_image_of_mem_span (repₛₗ (D.standard R) Λ)
        (hT ▸ Submodule.mem_top (x := a)))
      ((hP.isLocallyIsomorphic_rep Λ).trans
        (.of_equiv (Representation.baseChangeTowerEquiv _).symm))
  · have : Module.FinitePresentation O
        (D.latticeSystem.obj Λ ⧸ (D.latticeSystem.transition h.le).range.toSubmodule) :=
      Module.finitePresentation_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _) <| by
        rw [Submodule.ker_mkQ]
        exact Submodule.fg_range _
    have : Module.FinitePresentation R
        ((D.standard R).obj Λ ⧸ ((D.standard R).transition h.le).range.toSubmodule) :=
      .of_equiv (D.latticeSystem.quotientBaseChangeEquiv R h.le).toLinearEquiv.symm
    have key : (P.quotient h.le).IsLocallyIsomorphic ((D.standard R).quotient h.le) :=
      .of_baseChange S T.finite_toSet
        (fun a ↦ (quotientₛₗ P h.le).prodMk_mem_span_image_of_mem_span
          (quotientₛₗ (D.standard R) h.le) (hT ▸ Submodule.mem_top (x := a))) <|
      (Representation.IsLocallyIsomorphic.of_equiv (P.quotientBaseChangeEquiv S h.le).symm).trans <|
      (hP.isLocallyIsomorphic_quotient h).trans <|
      .of_equiv <| (Representation.baseChangeTowerEquiv _).symm.trans <|
        (D.latticeSystem.quotientBaseChangeEquiv R h.le).symm.baseChange S
    exact key.trans (.of_equiv (D.latticeSystem.quotientBaseChangeEquiv R h.le))

end IsLocallyStandard

end TauCeti.ELDatum.PeriodicSystem
