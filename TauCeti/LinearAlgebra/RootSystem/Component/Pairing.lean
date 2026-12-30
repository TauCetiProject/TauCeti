/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.LinearAlgebra.RootSystem.Component.Basic

/-!
# The root pairing of an irreducible component

The roots and coroots of an irreducible component of a finite root system over a field form a root
pairing on the component space and its coroot analogue, whose non-orthogonality graph is the
component. It is a root system, irreducible when `2 ≠ 0` in the field, so each component gives an
irreducible root system and, by `RootPairing.isInternal_componentSpace`, the ambient space is the
direct sum of their spaces. The component pairing inherits being crystallographic and being
reduced. An equivalence of root pairings `e : P ≃ Q` restricts to an equivalence from the pairing
of each component `C` of `P` to that of the corresponding component `e.componentEquiv C` of `Q`.

The pairing between the two component spaces is perfect because a root or coroot of a component is
orthogonal to everything in the other components, so nondegeneracy of the ambient pairing already
holds on the component.

## Main definitions

* `RootPairing.componentPairing`: the root pairing of an irreducible component.
* `RootPairing.corootComponentProj`: the projection of the coweights to the coroot space of an
  irreducible component, the analogue of `RootPairing.componentProj` for coweights.
* `RootPairing.Equiv.componentPairingEquiv`: the equivalence of component pairings induced by an
  equivalence of root pairings.

## Main results

* `RootPairing.nonorthogonalGraph_componentPairing`: the graph of the component pairing is the
  component.
* `RootPairing.isIrreducible_componentPairing`: the component pairing is irreducible when
  `2 ≠ 0` in the field.
* `RootPairing.componentProj_reflection_of_eq`: the projection onto the component space of `C`
  carries the reflections at roots of `C` to the reflections of the component pairing.
* `RootPairing.corootComponentProj_eq_iff`: the projection of a coweight to the coroot space of `C`
  is determined by the values of the roots of `C`.
* `RootPairing.sum_corootComponentProj`: every coweight is the sum of its component projections.
* `RootPairing.Equiv.componentPairingEquiv_weightMap_componentProj`: the equivalence of component
  pairings intertwines the projections onto the component spaces.
* `RootPairing.Equiv.componentPairingEquiv_comp`, `RootPairing.Equiv.componentPairingEquiv_mul`:
  the equivalences of component pairings induced by equivalences compose like the equivalences.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §1, no. 2.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), Appendix C, C.23 and C.55.
-/

public section

open Submodule (span)

namespace RootPairing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N)

variable {P} in
/-- The ambient pairing restricted to a component space and its coroot analogue is perfect. -/
instance isPerfPair_domRestrict₁₂_componentSpace [Finite ι] [P.IsRootSystem] (C : P.Component) :
    (P.toLinearMap.domRestrict₁₂ (P.componentSpace C) (P.corootComponentSpace C)).IsPerfPair := by
  have : FiniteDimensional K (P.componentSpace C) := by
    rw [componentSpace_def]
    exact FiniteDimensional.span_of_finite K (Set.toFinite _)
  refine .of_injective ?_ ?_
  · refine injective_iff_map_eq_zero _ |>.mpr fun x hx ↦ Subtype.ext ?_
    refine P.eq_zero_iff_forall_coroot'_eq_zero.mpr fun j ↦ ?_
    by_cases hj : P.componentOf j = C
    · simpa [LinearMap.domRestrict₁₂_apply] using
        LinearMap.congr_fun hx ⟨P.coroot j, hj ▸ coroot_mem_corootComponentSpace j⟩
    · exact coroot'_eq_zero_of_mem_componentSpace hj x.property
  · refine injective_iff_map_eq_zero _ |>.mpr fun y hy ↦ Subtype.ext ?_
    refine P.flip.eq_zero_iff_forall_coroot'_eq_zero.mpr fun j ↦ ?_
    by_cases hj : P.componentOf j = C
    · simpa [LinearMap.domRestrict₁₂_apply] using
        LinearMap.congr_fun hy ⟨P.root j, hj ▸ root_mem_componentSpace j⟩
    · exact root'_eq_zero_of_mem_corootComponentSpace hj y.property

/-- The **root pairing of an irreducible component** of a finite root system over a field: the roots
and coroots of the component, on the component space and its coroot analogue. The reflection
permutations are those of the ambient pairing, by `RootPairing.componentOf_reflectionPerm`. -/
noncomputable def componentPairing [Finite ι] [P.IsRootSystem] (C : P.Component) :
    RootPairing C.supp K (P.componentSpace C) (P.corootComponentSpace C) where
  toLinearMap := P.toLinearMap.domRestrict₁₂ _ _
  root := ⟨fun i ↦ ⟨P.root i, root_mem_componentSpace_of_mem_supp i.property⟩,
    fun _ _ h ↦ Subtype.ext (P.root.injective (congrArg Subtype.val h))⟩
  coroot := ⟨fun i ↦ ⟨P.coroot i, coroot_mem_corootComponentSpace_of_mem_supp i.property⟩,
    fun _ _ h ↦ Subtype.ext (P.coroot.injective (congrArg Subtype.val h))⟩
  root_coroot_two i := P.root_coroot_two i
  reflectionPerm i := (P.reflectionPerm i).subtypeEquiv fun j ↦ by
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, componentOf_reflectionPerm]
  reflectionPerm_root i j := Subtype.ext (P.reflectionPerm_root i j)
  reflectionPerm_coroot i j := Subtype.ext (P.reflectionPerm_coroot i j)

section

variable [Finite ι] [P.IsRootSystem] (C : P.Component)

@[simp]
theorem coe_componentPairing_root (i : C.supp) :
    ((P.componentPairing C).root i : M) = P.root i :=
  (rfl)

@[simp]
theorem coe_componentPairing_coroot (i : C.supp) :
    ((P.componentPairing C).coroot i : N) = P.coroot i :=
  (rfl)

@[simp]
theorem componentPairing_toLinearMap_apply (x : P.componentSpace C)
    (y : P.corootComponentSpace C) :
    (P.componentPairing C).toLinearMap x y = P.toLinearMap x y :=
  (rfl)

@[simp]
theorem componentPairing_pairing (i j : C.supp) :
    (P.componentPairing C).pairing i j = P.pairing i j :=
  (rfl)

@[simp]
theorem coe_componentPairing_reflectionPerm (i j : C.supp) :
    ((P.componentPairing C).reflectionPerm i j : ι) = P.reflectionPerm i j :=
  (rfl)

@[simp]
theorem coe_componentPairing_reflection_apply (i : C.supp) (x : P.componentSpace C) :
    ((P.componentPairing C).reflection i x : M) = P.reflection i x :=
  (rfl)

variable {P C} in
/-- The component projection carries the reflection at a root of `C` to the reflection of the
component pairing. -/
theorem componentProj_reflection_of_eq {i : ι} (h : P.componentOf i = C) (x : M) :
    P.componentProj C (P.reflection i x) =
      (P.componentPairing C).reflection ⟨i, h⟩ (P.componentProj C x) := by
  ext
  rw [coe_componentProj_reflection, coe_componentPairing_reflection_apply]

/-- The non-orthogonality graph of the component pairing is the component itself, as an induced
subgraph of the ambient non-orthogonality graph. -/
theorem nonorthogonalGraph_componentPairing :
    (P.componentPairing C).nonorthogonalGraph = C.toSimpleGraph := by
  ext i j
  simp [SimpleGraph.ConnectedComponent.toSimpleGraph, IsOrthogonal, Subtype.ext_iff]

instance isRootSystem_componentPairing : (P.componentPairing C).IsRootSystem where
  span_root_eq_top :=
    (Submodule.span_range_subtype_eq_top_iff _ fun i : C.supp ↦
      root_mem_componentSpace_of_mem_supp i.property).mpr <| by
        rw [componentSpace_def, Set.image_eq_range]
  span_coroot_eq_top :=
    (Submodule.span_range_subtype_eq_top_iff _ fun i : C.supp ↦
      coroot_mem_corootComponentSpace_of_mem_supp i.property).mpr <| by
        rw [corootComponentSpace_def, Set.image_eq_range]

/-- **The root pairing of an irreducible component is irreducible.** -/
instance isIrreducible_componentPairing [NeZero (2 : K)] : (P.componentPairing C).IsIrreducible :=
  isIrreducible_iff_connected_nonorthogonalGraph.mpr <| by
    rw [nonorthogonalGraph_componentPairing]
    exact C.connected_toSimpleGraph

instance isValuedIn_componentPairing (S : Type*) [CommRing S] [Algebra S K] [P.IsValuedIn S] :
    (P.componentPairing C).IsValuedIn S where
  exists_value i j := IsValuedIn.exists_value (P := P) (S := S) (i : ι) j

/-- The `S`-valued pairings of the component pairing are those of the ambient pairing. -/
@[simp]
theorem componentPairing_pairingIn (S : Type*) [CommRing S] [Algebra S K] [P.IsValuedIn S]
    (i j : C.supp) : (P.componentPairing C).pairingIn S i j = P.pairingIn S i j :=
  (rfl)

instance isReduced_componentPairing [P.IsReduced] : (P.componentPairing C).IsReduced where
  eq_or_eq_neg i j hij := by
    have hinj : ¬ LinearIndependent K ![P.root i, P.root j] := fun h ↦ hij <| by
      refine LinearIndependent.of_comp (P.componentSpace C).subtype ?_
      convert h using 1
      ext k
      fin_cases k <;> rfl
    refine (IsReduced.eq_or_eq_neg (P := P) i j hinj).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact Subtype.ext h
    · exact Subtype.ext h

/-! ### The projection of coweights to a component -/

/-- The **projection of the coweights to the coroot space of an irreducible component** `C` of a
root system: the vector of the coroot space of `C` on which the roots of `C` take the same values
(`RootPairing.corootComponentProj_eq_iff`). It is not defined as `P.flip.componentProj`, since the
components of `P.flip` are those of `P` only by the propositional equality
`RootPairing.nonorthogonalGraph_flip`. -/
noncomputable def corootComponentProj : N →ₗ[K] P.corootComponentSpace C :=
  (P.componentPairing C).toLinearMap.flip.toPerfPair.symm.toLinearMap ∘ₗ
    LinearMap.lcomp K K (P.componentSpace C).subtype ∘ₗ P.toLinearMap.flip

/-- The weights in the span of the roots of `C` take the same values on a coweight and on its
projection to `C`. -/
@[simp]
theorem toLinearMap_corootComponentProj (x : P.componentSpace C) (y : N) :
    P.toLinearMap x (P.corootComponentProj C y : N) = P.toLinearMap x y := by
  rw [← componentPairing_toLinearMap_apply, corootComponentProj, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.apply_toPerfPair_flip,
    LinearMap.lcomp_apply, Submodule.subtype_apply, LinearMap.flip_apply]

/-- The roots of `C` take the same values on a coweight and on its projection to `C`. -/
theorem root'_corootComponentProj (j : C.supp) (y : N) :
    (P.componentPairing C).root' j (P.corootComponentProj C y) = P.root' j y := by
  rw [root', componentPairing_toLinearMap_apply, toLinearMap_corootComponentProj,
    coe_componentPairing_root]

/-- The value of a root of `C` on the projection of a coweight to `C`, in simp normal form. -/
@[simp]
theorem toLinearMap_root_corootComponentProj (j : C.supp) (y : N) :
    P.toLinearMap (P.root j) (P.corootComponentProj C y : N) = P.root' j y := by
  rw [root', ← coe_componentPairing_root, toLinearMap_corootComponentProj]

variable {P C} in
/-- **The projection of a coweight to a component is determined by the values of the roots of the
component.** -/
theorem corootComponentProj_eq_iff {y : N} {z : P.corootComponentSpace C} :
    P.corootComponentProj C y = z ↔
      ∀ j : C.supp, (P.componentPairing C).root' j z = P.root' j y := by
  refine ⟨fun h j ↦ by rw [← h, root'_corootComponentProj], fun h ↦ ?_⟩
  refine (LinearMap.IsPerfPair.bijective_right (P.componentPairing C).toLinearMap).injective
    (LinearMap.ext_on_range (IsRootSystem.span_root_eq_top (P := P.componentPairing C)) fun j ↦ ?_)
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  exact (P.root'_corootComponentProj C j y).trans (h j).symm

/-- On the coroot space of `C`, the projection to `C` is the identity. -/
theorem corootComponentProj_apply_of_mem {y : N} (hy : y ∈ P.corootComponentSpace C) :
    P.corootComponentProj C y = ⟨y, hy⟩ :=
  corootComponentProj_eq_iff.mpr fun j ↦ by
    rw [root', componentPairing_toLinearMap_apply, coe_componentPairing_root]

variable {C} in
/-- The projection to `C` kills the coroot spaces of the other components. -/
theorem corootComponentProj_apply_of_ne {D : P.Component} (hCD : D ≠ C) {y : N}
    (hy : y ∈ P.corootComponentSpace D) : P.corootComponentProj C y = 0 :=
  corootComponentProj_eq_iff.mpr fun j ↦ by
    rw [map_zero, root'_eq_zero_of_mem_corootComponentSpace (j.property.trans_ne hCD.symm) hy]

/-- The projection of a coroot of `C` is that coroot of the component. -/
@[simp]
theorem corootComponentProj_coroot (i : C.supp) :
    P.corootComponentProj C (P.coroot i) = (P.componentPairing C).coroot i :=
  (P.corootComponentProj_apply_of_mem C
    (coroot_mem_corootComponentSpace_of_mem_supp i.property)).trans
    (Subtype.ext (P.coe_componentPairing_coroot C i).symm)

variable {C} in
/-- The projection of a coroot of another component vanishes. -/
theorem corootComponentProj_coroot_of_ne {i : ι} (hi : P.componentOf i ≠ C) :
    P.corootComponentProj C (P.coroot i) = 0 :=
  P.corootComponentProj_apply_of_ne hi (coroot_mem_corootComponentSpace i)

/-- **Every coweight is the sum of its component projections.** -/
theorem sum_corootComponentProj [Fintype P.Component] (y : N) :
    ∑ C, (P.corootComponentProj C y : N) = y := by
  suffices h : ∑ C, (P.corootComponentSpace C).subtype ∘ₗ P.corootComponentProj C =
      LinearMap.id by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun h y
  refine LinearMap.ext_on_range (IsRootSystem.span_coroot_eq_top (P := P)) fun i ↦ ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single (P.componentOf i)
    (fun D _ hD ↦ by simp [P.corootComponentProj_coroot_of_ne hD.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [P.corootComponentProj_apply_of_mem _ (coroot_mem_corootComponentSpace i)]

end

/-! ### The equivalence of component pairings -/

namespace Equiv

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module K M₂] [AddCommGroup N₂] [Module K N₂]
  {P} {Q : RootPairing ι₂ K M₂ N₂} [Finite ι] [P.IsRootSystem] [Finite ι₂] [Q.IsRootSystem]

/-- The **equivalence of component pairings** induced by an equivalence of root pairings `e`: the
restrictions of the weight and coweight equivalences of `e` to the component spaces of `C` and of
the corresponding component `D = e.componentEquiv C` of `Q`, along the bijection of the roots of the
two components. Taking `D` with a proof `hD` of this equality, rather than `e.componentEquiv C`
itself, lets an automorphism mapping `C` to itself restrict to an automorphism of the pairing
of `C`. -/
noncomputable def componentPairingEquiv (e : P.Equiv Q) (C : P.Component) {D : Q.Component}
    (hD : e.componentEquiv C = D) : (P.componentPairing C).Equiv (Q.componentPairing D) where
  weightMap := (e.weightEquiv.submoduleMap (P.componentSpace C)).trans
    (LinearEquiv.ofEq _ _ ((e.map_componentSpace C).trans (congrArg Q.componentSpace hD)))
  coweightMap := ((e.coweightEquiv.submoduleMap (Q.corootComponentSpace D)).trans
    (LinearEquiv.ofEq _ _ ((congrArg (fun D ↦ (Q.corootComponentSpace D).map
      e.coweightEquiv.toLinearMap) hD.symm).trans (e.map_corootComponentSpace C)))).toLinearMap
  indexEquiv := e.indexEquiv.subtypeEquiv fun _ ↦ hD ▸ e.indexEquiv_mem_supp_iff.symm
  weight_coweight_transpose := by
    ext y x
    simpa using e.toLinearMap_weightEquiv x.val y.val
  root_weightMap := by
    ext i
    simp [Hom.root_weightMap_apply]
  coroot_coweightMap := by
    ext i
    simp [Hom.coroot_coweightMap_apply]
  bijective_weightMap := LinearEquiv.bijective _
  bijective_coweightMap := LinearEquiv.bijective _

variable (e : P.Equiv Q) (C : P.Component) {D : Q.Component} (hD : e.componentEquiv C = D)

@[simp]
theorem coe_componentPairingEquiv_weightMap_apply (x : P.componentSpace C) :
    ((e.componentPairingEquiv C hD).toHom.weightMap x : M₂) = e.toHom.weightMap x :=
  (rfl)

@[simp]
theorem coe_componentPairingEquiv_coweightMap_apply (y : Q.corootComponentSpace D) :
    ((e.componentPairingEquiv C hD).toHom.coweightMap y : N) = e.toHom.coweightMap y :=
  (rfl)

@[simp]
theorem coe_componentPairingEquiv_indexEquiv_apply (i : C.supp) :
    ((e.componentPairingEquiv C hD).indexEquiv i : ι₂) = e.indexEquiv i :=
  (rfl)

/-- **The equivalence of component pairings intertwines the component projections**: projecting
onto the component space of `C` and then applying the equivalence of component pairings is
applying `e` and then projecting onto the component space of the corresponding component. -/
theorem componentPairingEquiv_weightMap_componentProj (x : M) :
    (e.componentPairingEquiv C hD).toHom.weightMap (P.componentProj C x) =
      Q.componentProj D (e.toHom.weightMap x) := by
  subst hD
  suffices h : e.toHom.weightMap ∘ₗ (P.componentSpace C).subtype ∘ₗ P.componentProj C =
      (Q.componentSpace (e.componentEquiv C)).subtype ∘ₗ
        Q.componentProj (e.componentEquiv C) ∘ₗ e.toHom.weightMap from
    Subtype.ext (LinearMap.congr_fun h x)
  refine LinearMap.ext_on_range (IsRootSystem.span_root_eq_top (P := P)) fun i ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Hom.root_weightMap_apply]
  by_cases h : P.componentOf i = C
  · subst h
    rw [componentProj_root_self, componentEquiv_componentOf, componentProj_root_self,
      Hom.root_weightMap_apply]
  · rw [componentProj_root_of_ne h, componentProj_root_of_ne (by
      rw [← componentEquiv_componentOf]
      exact e.componentEquiv.injective.ne h)]
    simp

/-- **The equivalences of component pairings compose**: for equivalences `f : P ≃ Q` and
`g : Q ≃ S`, the equivalence of component pairings induced by `g.comp f` is the composite of those
induced by `f` and by `g`. -/
@[simp]
theorem componentPairingEquiv_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [Module K M₃]
    [AddCommGroup N₃] [Module K N₃] {S : RootPairing ι₃ K M₃ N₃} [Finite ι₃] [S.IsRootSystem]
    (f : P.Equiv Q) (g : Q.Equiv S) {D : Q.Component} {E : S.Component}
    (hD : f.componentEquiv C = D) (hE : g.componentEquiv D = E) :
    (g.componentPairingEquiv D hE).comp (f.componentPairingEquiv C hD) =
      (g.comp f).componentPairingEquiv C (by subst hD hE; exact C.ind fun i ↦ by simp) := by
  ext <;> simp

/-- The equivalences of component pairings induced by automorphisms `σ` and `τ` compose to the one
induced by `σ * τ`: the case `Q = S = P` of
`RootPairing.Equiv.componentPairingEquiv_comp`. -/
theorem componentPairingEquiv_mul (σ τ : P.Aut) {D E : P.Component} (hD : τ.componentEquiv C = D)
    (hE : σ.componentEquiv D = E) :
    (σ.componentPairingEquiv D hE).comp (τ.componentPairingEquiv C hD) =
      (σ * τ).componentPairingEquiv C
        (by rw [componentEquiv_mul, Equiv.Perm.mul_apply, hD, hE]) :=
  componentPairingEquiv_comp C τ σ hD hE

end Equiv

end RootPairing
