/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.Opposite
public import TauCeti.AlgebraicTopology.DGNerve.RightMappingSpace
public import TauCeti.AlgebraicTopology.DoldKan.SimplexChainMap.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.LeftMappingSpace
import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Left mapping spaces of the differential graded nerve

For objects `X` and `Y` of a differential graded category `C`, the left mapping space
`Hom^L_{N_dg(C)}(X, Y)` is computed by the same model as the right mapping space: it is isomorphic
to the simplicial set `(dgHomComplex R X Y).simplexChainMaps` of chain maps from the normalized
chains of the standard simplices to the good truncation `τ_{≥ 0} Hom_C(X, Y)`, and hence to the
Dold–Kan construction `(cochainToSSet R).obj (dgHomComplex R X Y)`. Left mapping spaces are the
fibres of coslices, so this is the form in which the Hom complexes enter universal properties of
colimits in the differential graded nerve.

The comparison reduces to the right mapping space by duality. The left mapping space is the
opposite of a right mapping space of the opposite simplicial set
(`SSet.leftMappingSpace.rightMappingSpaceOpIso`), the opposite of `N_dg(C)` is `N_dg(Cᵒᵖ)`
(`TauCeti.dgNerve.opIso`), and the Hom complex of `Cᵒᵖ` from `op Y` to `op X` is `Hom_C(X, Y)`
(`TauCeti.dgHomComplex_op`). The right mapping space of `N_dg(Cᵒᵖ)` therefore gives the opposite of
the normalized-chain model, which signed vertex reversal identifies with the model itself
(`CochainComplex.simplexChainMapsOpIso`).

An `n`-simplex of `Hom^L_{N_dg(C)}(X, Y)` is an `(n + 1)`-simplex of `N_dg(C)` with first vertex
`X` whose last `n + 1` vertices span the constant simplex at `Y`. The reversal multiplies the value
on a set `J` of vertices by `(-1) ^ (#J * (#J - 1) / 2)`, while the sign of `TauCeti.dgNerve.opIso`
and the sign in the right comparison cancel. So the value of the chain map on `J` is the coherence
from the initial vertex through all vertices of `J` but the last to the last vertex of `J`,
multiplied by `(-1) ^ (#J choose 2)`. In the right comparison the sign is
`(-1) ^ (#J - 1 choose 2)`. On a single vertex, that is, on an edge of `N_dg(C)`, both signs are
trivial. A homotopy `η` with `d η = f - g` is an edge of the left mapping space from `f` to `g`, and
its value is `-η`: the differential `g - f` is the value at the target minus that at the source.

## Main definitions and results

* `TauCeti.dgNerve.leftMappingSpaceOpIso`: `Hom^L_{N_dg(C)}(X, Y)` is the opposite of
  `Hom^R_{N_dg(Cᵒᵖ)}(op Y, op X)`.
* `TauCeti.dgNerve.mem_leftMappingSpace_iff`: the simplices of `Hom^L_{N_dg(C)}(X, Y)`.
* `TauCeti.dgNerve.leftMappingSpaceIso`, `TauCeti.dgNerve.leftMappingSpaceEquiv`: the comparison
  with the normalized-chain model, as an isomorphism of simplicial sets and on `n`-simplices.
* `TauCeti.dgNerve.leftMappingSpaceEquiv_apply_val_insert_heq`: its values in terms of coherences.
* `TauCeti.dgNerve.leftMappingSpaceEdge`: the edge of the left mapping space given by a homotopy.
* `TauCeti.dgNerve.leftMappingSpaceIsoCochainToSSet`: `Hom^L_{N_dg(C)}(X, Y)` is isomorphic to the
  Dold–Kan construction on `τ_{≥ 0} Hom_C(X, Y)`.

## References

* J. Lurie, *Higher Algebra*, Construction 1.3.1.6 and Remark 1.3.1.12.
* J. Lurie, *Higher Topos Theory*, §1.2.2 (left and right mapping spaces).
-/

public section

open CategoryTheory Finset Opposite Simplicial

namespace TauCeti

universe v u

open DGNerve

namespace dgNerve

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {n : ℕ}

/-! ### Left mapping spaces as opposites of right mapping spaces -/

/-- The left mapping space `Hom^L_{N_dg(C)}(X, Y)` is the opposite of the right mapping space
`Hom^R_{N_dg(Cᵒᵖ)}(op Y, op X)`, by signed reflection of simplices. -/
noncomputable def leftMappingSpaceOpIso (X Y : C) :
    ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) ≅
      ((dgNerve R Cᵒᵖ).rightMappingSpace ((dgNerveEquiv R Cᵒᵖ).symm (op Y))
        ((dgNerveEquiv R Cᵒᵖ).symm (op X)) : SSet).op :=
  SSet.leftMappingSpace.rightMappingSpaceOpIso _ _ ≪≫
    SSet.opFunctor.mapIso (asIso (SSet.rightMappingSpace.map _ _ (opIso R C).hom) ≪≫
      SSet.Subcomplex.eqToIso (by
        rw [opIso_hom_app_dgNerveEquiv_symm, opIso_hom_app_dgNerveEquiv_symm]))

/-- The isomorphism `leftMappingSpaceOpIso` reflects the simplex of the differential graded nerve
underlying a simplex of the left mapping space. -/
@[simp]
theorem coe_opObjEquiv_leftMappingSpaceOpIso_hom_app {X Y : C}
    (s : ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌) :
    dsimp% (SSet.opObjEquiv ((leftMappingSpaceOpIso X Y).hom.app _ s)).val =
      Simplex.op (n := n + 1) s.val := by
  simp only [leftMappingSpaceOpIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    SSet.Subcomplex.eqToIso_hom, NatTrans.comp_app, types_comp_apply, SSet.opFunctor_map,
    Equiv.apply_symm_apply]
  rw [SSet.Subcomplex.homOfLE_app_val, SSet.rightMappingSpace.map_app_coe,
    SSet.leftMappingSpace.coe_opObjEquiv_rightMappingSpaceOpIso_hom_app]
  -- `rw` does not see that `joinVertex.obj ⦋n⦌` is `⦋n + 1⦌`, which holds by definition.
  exact opIso_hom_app R C (Δ := op ⦋n + 1⦌) _

/-- The inverse of `leftMappingSpaceOpIso` reflects the underlying simplex back. -/
@[simp]
theorem coe_leftMappingSpaceOpIso_inv_app {X Y : C}
    (t : ((dgNerve R Cᵒᵖ).rightMappingSpace ((dgNerveEquiv R Cᵒᵖ).symm (op Y))
        ((dgNerveEquiv R Cᵒᵖ).symm (op X)) : SSet).op _⦋n⦌) :
    dsimp% ((leftMappingSpaceOpIso X Y).inv.app _ t).val =
      Simplex.unop (n := n + 1) (SSet.opObjEquiv t).val := by
  obtain ⟨s, rfl⟩ := ((leftMappingSpaceOpIso X Y).app _).toEquiv.surjective t
  simp only [Iso.toEquiv_fun, Iso.app_hom, Iso.hom_inv_id_app_apply]
  rw [coe_opObjEquiv_leftMappingSpaceOpIso_hom_app]
  -- By definition, the simplex `s.val` of the nerve is a `Simplex R C (n + 1)`.
  exact (Simplex.unop_op (n := n + 1) s.val).symm

/-- **The left mapping spaces of the differential graded nerve.** For objects `X` and `Y` of a
differential graded category, `Hom^L_{N_dg(C)}(X, Y)` is isomorphic to the simplicial set of chain
maps from the normalized chains of the standard simplices to the good truncation
`τ_{≥ 0} Hom_C(X, Y)`. The target is that of `TauCeti.dgNerve.rightMappingSpaceIso`. -/
noncomputable def leftMappingSpaceIso (X Y : C) :
    ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) ≅
      SSet.uliftFunctor.{u, v}.obj (dgHomComplex R X Y).simplexChainMaps :=
  leftMappingSpaceOpIso X Y ≪≫
    SSet.opFunctor.mapIso (rightMappingSpaceIso (R := R) (op Y) (op X)) ≪≫
    (SSet.opFunctorCompUliftFunctorIso.{v, u}.app
      (dgHomComplex R (op Y) (op X)).simplexChainMaps).symm ≪≫
    SSet.uliftFunctor.mapIso (dgHomComplex R X Y).simplexChainMapsOpIso

/-- The `n`-simplices of the left mapping space `Hom^L_{N_dg(C)}(X, Y)` are the chain maps from the
normalized chains of `Δ[n]` to the good truncation `τ_{≥ 0} Hom_C(X, Y)`. An `n`-simplex goes to its
coherences from the initial vertex, with signs
(`TauCeti.dgNerve.leftMappingSpaceEquiv_apply_val_insert_heq`). -/
noncomputable def leftMappingSpaceEquiv (X Y : C) (n : ℕ) :
    ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌ ≃ (dgHomComplex R X Y).SimplexChainMap n :=
  ((leftMappingSpaceIso X Y).app (op ⦋n⦌)).toEquiv.trans Equiv.ulift

/-- The isomorphism `leftMappingSpaceIso` sends an `n`-simplex to its simplex chain map
`leftMappingSpaceEquiv`. -/
theorem leftMappingSpaceIso_hom_app_apply (X Y : C) (Δ : SimplexCategoryᵒᵖ)
    (s : ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj Δ) :
    (leftMappingSpaceIso X Y).hom.app Δ s = ULift.up (leftMappingSpaceEquiv X Y Δ.unop.len s) :=
  (rfl)

/-- The inverse of `leftMappingSpaceIso` sends a simplex chain map to its `n`-simplex under
`leftMappingSpaceEquiv`. -/
theorem leftMappingSpaceIso_inv_app_apply (X Y : C) (Δ : SimplexCategoryᵒᵖ)
    (g : (SSet.uliftFunctor.{u, v}.obj (dgHomComplex R X Y).simplexChainMaps).obj Δ) :
    (leftMappingSpaceIso X Y).inv.app Δ g = (leftMappingSpaceEquiv X Y Δ.unop.len).symm g.down :=
  (rfl)

/-- The chain map of a simplex of the left mapping space is the signed vertex reversal of the chain
map of the reflected simplex of `Hom^R_{N_dg(Cᵒᵖ)}(op Y, op X)`. -/
theorem leftMappingSpaceEquiv_apply {X Y : C}
    (s : ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌) :
    leftMappingSpaceEquiv X Y n s =
      CochainComplex.SimplexChainMap.reverse (K := dgHomComplex R X Y)
        (rightMappingSpaceEquiv (R := R) (op Y) (op X) n
          (SSet.opObjEquiv ((leftMappingSpaceOpIso X Y).hom.app _ s))) := by
  apply ULift.up_injective
  rw [← leftMappingSpaceIso_hom_app_apply X Y (op ⦋n⦌) s, leftMappingSpaceIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, NatTrans.comp_app,
    types_comp_apply, SSet.opFunctor_map, rightMappingSpaceIso_hom_app_apply]
  rw [SSet.opFunctorCompUliftFunctorIso_inv_app_app_apply]
  -- What remains is `simplexChainMapsOpIso` under `ULift`: by definition `SSet.uliftFunctor.map`
  -- acts under `ULift.up`, and the Hom complexes of `Cᵒᵖ` and `C` agree (`dgHomComplex_op`).
  exact congrArg ULift.up ((dgHomComplex R X Y).simplexChainMapsOpIso_hom_app_apply (op ⦋n⦌) _)

/-- A simplex of the differential graded nerve lies in `Hom^L_{N_dg(C)}(X, Y)` exactly when its
reflection lies in `Hom^R_{N_dg(Cᵒᵖ)}(op Y, op X)`. -/
theorem op_mem_rightMappingSpace_iff {X Y : C} (σ : Simplex R C (n + 1)) :
    σ.op ∈ ((dgNerve R Cᵒᵖ).rightMappingSpace ((dgNerveEquiv R Cᵒᵖ).symm (op Y))
        ((dgNerveEquiv R Cᵒᵖ).symm (op X))).obj (op ⦋n⦌) ↔
      σ ∈ ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
        ((dgNerveEquiv R C).symm Y)).obj (op ⦋n⦌) := by
  constructor
  · intro h
    have := ((leftMappingSpaceOpIso X Y).inv.app (op ⦋n⦌)
      (SSet.opObjEquiv.symm ⟨σ.op, h⟩)).property
    rw [coe_leftMappingSpaceOpIso_inv_app, Equiv.apply_symm_apply, Simplex.unop_op] at this
    exact this
  · intro h
    have := (SSet.opObjEquiv ((leftMappingSpaceOpIso X Y).hom.app (op ⦋n⦌) ⟨σ, h⟩)).property
    rwa [coe_opObjEquiv_leftMappingSpaceOpIso_hom_app] at this

/-- A coherence of the reflected simplex, at given reflected indices, with its sign. -/
private theorem op_coh_heq (σ : Simplex R C n) {i j i' j' : Fin (n + 1)}
    {S S' : Finset (Fin (n + 1))} {d : ℤ} {hij : i ≤ j} {hS : S ⊆ Ioo i j} {hd : d + #S = 0}
    {hij' : i' ≤ j'} {hS' : S' ⊆ Ioo i' j'} {hd' : d + #S' = 0}
    (hi : j.rev = i') (hj : i.rev = j') (hSS' : S.image Fin.rev = S') {r : ℕ} (hr : #S = r) :
    σ.op.coh i j S d hij hS hd ≍
      (r.choose 2 : ℤ).negOnePow • σ.coh i' j' S' d hij' hS' hd' := by
  subst hi hj hSS' hr
  exact heq_of_eq (σ.op_coh i j S d hij hS hd)

private theorem eq_zero_iff_of_heq_units_smul {A B A' B' : C} {d : ℤ} (hA : A = A') (hB : B = B')
    (u : ℤˣ) {a : DGHom R d A B} {b : DGHom R d A' B'} (h : a ≍ u • b) : a = 0 ↔ b = 0 := by
  subst hA hB
  rw [eq_of_heq h, smul_eq_zero_iff_eq]

private theorem heq_of_units_smul_heq {A B A' B' : C} {d : ℤ} (hA : A = A') (hB : B = B')
    (u : ℤˣ) {a : DGHom R d A B} {b : DGHom R d A' B'} (h : u • a ≍ u • b) : a ≍ b := by
  subst hA hB
  exact heq_of_eq (smul_left_cancel u (eq_of_heq h))

/-- The coherences of the reflected simplex with interior vertices vanish away from the last vertex
exactly when those of the simplex vanish away from the initial vertex. -/
private theorem forall_op_coh_eq_zero_iff (σ : Simplex R C n) :
    (∀ i j S d hij hS hd, j ≠ Fin.last n → S.Nonempty → σ.op.coh i j S d hij hS hd = 0) ↔
      ∀ i j S d hij hS hd, i ≠ 0 → S.Nonempty → σ.coh i j S d hij hS hd = 0 := by
  constructor
  · intro h i j S d hij hS hd hi hne
    exact (eq_zero_iff_of_heq_units_smul (by simp) (by simp) _ (op_coh_heq σ (Fin.rev_rev i)
      (Fin.rev_rev j) (by simp [image_image, Function.comp_def]) rfl)).1
        (h j.rev i.rev (S.image Fin.rev) d (Fin.rev_le_rev.2 hij)
          ((image_subset_image hS).trans_eq (Fin.finsetImage_rev_Ioo i j))
          (by rwa [card_image_of_injective _ Fin.rev_injective])
          (by rwa [← Fin.rev_zero, Fin.rev_inj.ne]) (hne.image _))
  · intro h i j S d hij hS hd hj hne
    exact (eq_zero_iff_of_heq_units_smul rfl rfl _ (op_coh_heq σ rfl rfl rfl rfl)).2
      (h j.rev i.rev (S.image Fin.rev) d (Fin.rev_le_rev.2 hij)
        ((image_subset_image hS).trans_eq (Fin.finsetImage_rev_Ioo i j))
        (by rwa [card_image_of_injective _ Fin.rev_injective])
        (by rwa [← Fin.rev_last, Fin.rev_inj.ne]) (hne.image _))

/-- The coherences of the reflected simplex without interior vertices are identities away from the
last vertex exactly when those of the simplex are identities away from the initial vertex. -/
private theorem forall_op_coh_empty_heq_iff (σ : Simplex R C n) (Y : C) :
    (∀ i j d hij hS hd, j ≠ Fin.last n → σ.op.coh i j ∅ d hij hS hd ≍ dgId R (op Y)) ↔
      ∀ i j d hij hS hd, i ≠ 0 → σ.coh i j ∅ d hij hS hd ≍ dgId R Y := by
  have hid : (dgId R (op Y) : DGHom R 0 (op Y) (op Y)) = dgId R Y := dgId_op R Y
  have key {i j i' j' : Fin (n + 1)} {d : ℤ} {hij hS hd hij' hS' hd'} (hi : j.rev = i')
      (hj : i.rev = j') : σ.op.coh i j ∅ d hij hS hd ≍ σ.coh i' j' ∅ d hij' hS' hd' := by
    simpa using op_coh_heq σ (hij := hij) (hS := hS) (hd := hd) (hij' := hij') (hS' := hS')
      (hd' := hd') hi hj (image_empty _) card_empty
  constructor
  · intro h i j d hij hS hd hi
    exact ((key (Fin.rev_rev i) (Fin.rev_rev j)).symm.trans (h j.rev i.rev d (Fin.rev_le_rev.2 hij)
      (empty_subset _) hd (by rwa [← Fin.rev_zero, Fin.rev_inj.ne]))).trans (heq_of_eq hid)
  · intro h i j d hij hS hd hj
    exact ((key rfl rfl).trans (h j.rev i.rev d (Fin.rev_le_rev.2 hij) (empty_subset _) hd
      (by rwa [← Fin.rev_last, Fin.rev_inj.ne]))).trans (heq_of_eq hid.symm)

/-- The simplices of the left mapping space `Hom^L_{N_dg(C)}(X, Y)`: an `(n + 1)`-simplex of the
differential graded nerve is an `n`-simplex of `Hom^L_{N_dg(C)}(X, Y)` exactly when its first object
is `X`, its last `n + 1` objects are `Y`, and its coherences between the last `n + 1` vertices are
identities without interior vertices and zero otherwise. -/
theorem mem_leftMappingSpace_iff {X Y : C} (σ : Simplex R C (n + 1)) :
    σ ∈ ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
        ((dgNerveEquiv R C).symm Y)).obj (op ⦋n⦌) ↔
      σ.obj 0 = X ∧ (∀ j : Fin (n + 1), σ.obj j.succ = Y) ∧
        (∀ i j S d hij hS hd, i ≠ 0 → S.Nonempty → σ.coh i j S d hij hS hd = 0) ∧
        ∀ i j d hij hS hd, i ≠ 0 → σ.coh i j ∅ d hij hS hd ≍ dgId R Y := by
  rw [← op_mem_rightMappingSpace_iff, mem_rightMappingSpace_iff, and_left_comm]
  refine and_congr (by simp) (and_congr ?_
    (and_congr (forall_op_coh_eq_zero_iff σ) (forall_op_coh_empty_heq_iff σ Y)))
  simp only [Simplex.op_obj, Fin.rev_castSucc, op_inj_iff]
  exact (Fin.rev_surjective.forall (p := fun j ↦ σ.obj j.succ = Y)).symm

/-- The value of the chain map attached to an `n`-simplex `σ` of `Hom^L_{N_dg(C)}(X, Y)` on
`insert j S`, for a set `S` of vertices below `j`, is the coherence of `σ` from the initial vertex
through `S` to `j`, multiplied by `(-1) ^ (#S + 1 choose 2)`, the orientation sign of the reversal
of `insert j S`. -/
theorem leftMappingSpaceEquiv_apply_val_insert_heq {X Y : C} (σ : Simplex R C (n + 1))
    (hσ : σ ∈ ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y)).obj (op ⦋n⦌)) {j : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Iio j) {d : ℤ} (hd : d + #S = 0) :
    (((#S + 1).choose 2 : ℕ) : ℤ).negOnePow •
        (leftMappingSpaceEquiv X Y n ⟨σ, hσ⟩).val (insert j S) d ≍
      σ.coh 0 j.succ (S.map (Fin.succEmb (n + 1))) d (Fin.zero_le _)
        (by
          intro a ha
          obtain ⟨s, hs, rfl⟩ := mem_map.1 ha
          exact mem_Ioo.2 ⟨Fin.succ_pos s, Fin.succ_lt_succ_iff.2 (mem_Iio.1 (hS hs))⟩)
        (by rwa [card_map]) := by
  have hj : j ∉ S := fun h ↦ notMem_Iio_self (hS h)
  have hS' : S.image Fin.rev ⊆ Ioi j.rev :=
    (image_subset_image hS).trans_eq (Fin.finsetImage_rev_Iio j)
  have hc : #(S.image Fin.rev) = #S := card_image_of_injective _ Fin.rev_injective
  have h := rightMappingSpaceEquiv_apply_val_insert_heq σ.op
    ((op_mem_rightMappingSpace_iff σ).2 hσ) hS' (d := d) (by rwa [hc])
  rw [leftMappingSpaceEquiv_apply, CochainComplex.SimplexChainMap.reverse_val,
    card_insert_of_notMem hj, smul_smul, Int.units_mul_self, one_smul, image_insert]
  have hσ' := (mem_leftMappingSpace_iff σ).1 hσ
  have hs : SSet.opObjEquiv ((leftMappingSpaceOpIso X Y).hom.app (op ⦋n⦌) ⟨σ, hσ⟩) =
      ⟨σ.op, (op_mem_rightMappingSpace_iff σ).2 hσ⟩ :=
    Subtype.ext (coe_opObjEquiv_leftMappingSpaceOpIso_hom_app _)
  rw [hs]
  refine heq_of_units_smul_heq hσ'.1.symm (hσ'.2.1 j).symm
    ((#(S.image Fin.rev)).choose 2 : ℤ).negOnePow (h.trans ?_)
  refine op_coh_heq σ (Fin.rev_last _) (by rw [Fin.rev_castSucc, Fin.rev_rev]) ?_ (card_map _)
  ext a
  simp [Fin.rev_castSucc]

/-- The value of the chain map attached to a simplex of the left mapping space on a vertex `j` is
the closed morphism along the edge from the initial vertex to `j`, without sign. -/
theorem leftMappingSpaceEquiv_apply_val_singleton_heq {X Y : C} (σ : Simplex R C (n + 1))
    (hσ : σ ∈ ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y)).obj (op ⦋n⦌)) (j : Fin (n + 1)) :
    (leftMappingSpaceEquiv X Y n ⟨σ, hσ⟩).val {j} 0 ≍
      σ.coh 0 j.succ ∅ 0 (Fin.zero_le _) (empty_subset _) (by simp) := by
  simpa using leftMappingSpaceEquiv_apply_val_insert_heq σ hσ (empty_subset (Iio j)) (d := 0)
    (by simp)

/-- `leftMappingSpaceEquiv_apply_val_singleton_heq` for a simplex of the left mapping space whose
underlying simplex of the differential graded nerve is known to be `τ`. -/
private theorem leftMappingSpaceEquiv_apply_val_singleton_heq_of_coe_eq {X Y : C}
    {s : ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌} {τ : Simplex R C (n + 1)} (hs : s.val = τ)
    (j : Fin (n + 1)) :
    (leftMappingSpaceEquiv X Y n s).val {j} 0 ≍
      τ.coh 0 j.succ ∅ 0 (Fin.zero_le _) (empty_subset _) (by simp) := by
  subst hs
  exact leftMappingSpaceEquiv_apply_val_singleton_heq _ s.property j

/-- The coherence of a `1`-simplex known to be the edge of `f` is `f`. -/
private theorem coh_zero_one_heq_of_eq_edge {X Y : C} {f : dgCycles R X Y} {τ : Simplex R C 1}
    (hτ : τ = Simplex.edge f) :
    τ.coh 0 1 ∅ 0 (Fin.zero_le _) (empty_subset _) (by simp) ≍ f.val := by
  subst hτ
  exact heq_of_eq (Simplex.edge_coh_zero_one f)

/-- The value of the chain map attached to a simplex of the left mapping space on an edge `i < j` is
minus the homotopy carried by the `2`-face spanned by the initial vertex, `i` and `j`. -/
theorem leftMappingSpaceEquiv_apply_val_pair_heq {X Y : C} (σ : Simplex R C (n + 1))
    (hσ : σ ∈ ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y)).obj (op ⦋n⦌)) {i j : Fin (n + 1)} (hij : i < j) :
    -(leftMappingSpaceEquiv X Y n ⟨σ, hσ⟩).val {i, j} (-1) ≍
      σ.coh 0 j.succ {i.succ} (-1) (Fin.zero_le _) (by simp [hij]) (by simp) := by
  rw [pair_comm]
  simpa using leftMappingSpaceEquiv_apply_val_insert_heq σ hσ (S := {i}) (j := j)
    (by simpa using hij) (d := -1) (by simp)

/-- **The comparison on edges**: the vertex of the left mapping space given by a closed degree-zero
morphism `f` goes to `f`. -/
@[simp]
theorem leftMappingSpaceEquiv_obj₀Equiv_symm_edgeMk_val {X Y : C} (f : dgCycles R X Y) :
    dsimp% (leftMappingSpaceEquiv X Y 0
      (SSet.leftMappingSpace.obj₀Equiv.symm (edgeMk R C f))).val {0} 0 = f.val := by
  have hf : (SSet.leftMappingSpace.obj₀Equiv.symm (edgeMk R C f)).val = Simplex.edge f :=
    (SSet.leftMappingSpace.obj₀Equiv_symm_apply_coe _).trans (edgeMk_edge R C f)
  exact eq_of_heq ((leftMappingSpaceEquiv_apply_val_singleton_heq_of_coe_eq hf 0).trans
    (coh_zero_one_heq_of_eq_edge rfl))

/-- A homotopy `η` with `d η = f - g` gives an edge from `f` to `g` in the left mapping space: the
`2`-simplex with edges `f`, the identity of `Y` and `g`, and with coherence `η`. -/
noncomputable def leftMappingSpaceEdge {X Y : C} (f g : dgCycles R X Y) (η : DGHom R (-1) X Y)
    (hη : dgDifferential R (-1) η = f.val - g.val) :
    SSet.Edge (X := (dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y))
      (SSet.leftMappingSpace.obj₀Equiv.symm (edgeMk R C f))
      (SSet.leftMappingSpace.obj₀Equiv.symm (edgeMk R C g)) :=
  (SSet.leftMappingSpace.edgeEquiv _ _).symm (.mk
    (Simplex.mk₂ f ⟨dgId R Y, (mem_dgCycles R).2 (dgDifferential_dgId R Y)⟩ g η
      (by rw [hη, dgCompZero_def, dgComp_dgId]))
    ((Simplex.mk₂_map_δ_two ..).trans (by simp))
    ((Simplex.mk₂_map_δ_zero ..).trans (by rw [← edgeMk_dgId, edgeMk_edge]))
    ((Simplex.mk₂_map_δ_one ..).trans (by simp)))

/-- The `2`-simplex of the differential graded nerve underlying the edge given by a homotopy. -/
@[simp]
theorem leftMappingSpaceEdge_edge_coe {X Y : C} (f g : dgCycles R X Y) (η : DGHom R (-1) X Y)
    (hη : dgDifferential R (-1) η = f.val - g.val) :
    dsimp% (leftMappingSpaceEdge f g η hη).edge.val =
      Simplex.mk₂ f ⟨dgId R Y, (mem_dgCycles R).2 (dgDifferential_dgId R Y)⟩ g η
        (by rw [hη, dgCompZero_def, dgComp_dgId]) :=
  SSet.leftMappingSpace.coe_edgeEquiv_symm_apply_edge _

/-- The chain map of the edge given by a homotopy from `f` to `g` has value `f` at its source. -/
@[simp]
theorem leftMappingSpaceEquiv_leftMappingSpaceEdge_val_zero {X Y : C} (f g : dgCycles R X Y)
    (η : DGHom R (-1) X Y) (hη : dgDifferential R (-1) η = f.val - g.val) :
    dsimp% (leftMappingSpaceEquiv X Y 1 (leftMappingSpaceEdge f g η hη).edge).val {0} 0 =
      f.val := by
  refine eq_of_heq ((leftMappingSpaceEquiv_apply_val_singleton_heq_of_coe_eq
    (leftMappingSpaceEdge_edge_coe f g η hη) 0).trans ?_)
  exact (heq_of_eq (Simplex.coh_map_δ_two ..).symm).trans
    (coh_zero_one_heq_of_eq_edge (Simplex.mk₂_map_δ_two ..))

/-- The chain map of the edge given by a homotopy from `f` to `g` has value `g` at its target. -/
@[simp]
theorem leftMappingSpaceEquiv_leftMappingSpaceEdge_val_one {X Y : C} (f g : dgCycles R X Y)
    (η : DGHom R (-1) X Y) (hη : dgDifferential R (-1) η = f.val - g.val) :
    dsimp% (leftMappingSpaceEquiv X Y 1 (leftMappingSpaceEdge f g η hη).edge).val {1} 0 =
      g.val := by
  refine eq_of_heq ((leftMappingSpaceEquiv_apply_val_singleton_heq_of_coe_eq
    (leftMappingSpaceEdge_edge_coe f g η hη) 1).trans ?_)
  exact (heq_of_eq (Simplex.coh_map_δ_one ..).symm).trans
    (coh_zero_one_heq_of_eq_edge (Simplex.mk₂_map_δ_one ..))

/-- **The comparison on one-dimensional homotopies**: the chain map of the edge given by a homotopy
`η` with `d η = f - g` has value `-η` on the nondegenerate edge of `Δ[1]`. -/
@[simp]
theorem leftMappingSpaceEquiv_leftMappingSpaceEdge_val_zero_one {X Y : C} (f g : dgCycles R X Y)
    (η : DGHom R (-1) X Y) (hη : dgDifferential R (-1) η = f.val - g.val) :
    dsimp% (leftMappingSpaceEquiv X Y 1 (leftMappingSpaceEdge f g η hη).edge).val {0, 1} (-1) =
      -η :=
  neg_eq_iff_eq_neg.1 (eq_of_heq ((leftMappingSpaceEquiv_apply_val_pair_heq (n := 1) _
    (leftMappingSpaceEdge f g η hη).edge.property (i := 0) (j := 1) (by decide)).trans
      ((congr_arg_heq (fun s : Simplex R C 2 ↦
        s.coh 0 2 {1} (-1) (by decide) (by decide) (by simp))
        (leftMappingSpaceEdge_edge_coe f g η hη)).trans
        (Simplex.mk₂_coh_zero_two_singleton_heq ..))))

/-- **The Dold–Kan description of the left mapping spaces of the differential graded nerve.**
For objects `X` and `Y` of a differential graded category, `Hom^L_{N_dg(C)}(X, Y)` is isomorphic to
`(cochainToSSet R).obj (dgHomComplex R X Y)`, the underlying simplicial set of the Dold–Kan
construction on the good truncation `τ_{≥ 0} Hom_C(X, Y)`. The target is that of
`TauCeti.dgNerve.rightMappingSpaceIsoCochainToSSet`. -/
noncomputable def leftMappingSpaceIsoCochainToSSet (X Y : C) :
    ((dgNerve R C).leftMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) ≅
      SSet.uliftFunctor.{u, v}.obj ((cochainToSSet R).obj (dgHomComplex R X Y)) :=
  leftMappingSpaceIso X Y ≪≫ SSet.uliftFunctor.mapIso
    ((dgHomComplex R X Y).simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R _).symm)

/-- `TauCeti.dgNerve.leftMappingSpaceIsoCochainToSSet` composes `leftMappingSpaceIso` with the
normalized-chain description `CochainComplex.simplexChainMapsIso` of the Dold–Kan construction. -/
theorem leftMappingSpaceIsoCochainToSSet_def (X Y : C) :
    leftMappingSpaceIsoCochainToSSet X Y = leftMappingSpaceIso X Y ≪≫ SSet.uliftFunctor.mapIso
      ((dgHomComplex R X Y).simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R _).symm) :=
  (rfl)

end dgNerve

end TauCeti
