/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Pair.FreeClass
public import TauCeti.AlgebraicTopology.Singular.Cubical.Basic
public import TauCeti.Topology.Homotopy.Cube.SquareSweep

/-!
# The relative homotopy class of a singular cube with boundary in a subspace

Let `B` be a subspace of a space `Y` and `b ∈ B`. A singular `(n + 2)`-cube `c` of
`Y` sending the boundary of the cube to `B` is a map of pairs out of `I × Iⁿ⁺¹`, the first
coordinate being the distinguished one, so it has a class
`TauCeti.SingularCube.relClass b c` in the quotient of `π_{n+2}(Y, B, b)` by the action of
`π₁(B, b)` (`TauCeti.RelHomotopyGroup.freeClass`).

The group structure of `π_{n+2}(Y, B, b)` is defined by concatenation along the coordinates other
than the first. This file shows that on classes of cubes the first coordinate plays no special
role:

* reflecting any coordinate, transposing two coordinates, and sweeping a square of coordinates
  (`TauCeti.squareSweep`) all invert the class;
* cutting a cube in half along any coordinate, when the wall between the halves goes to `B`, writes
  its class as the product of the classes of the halves.

For the coordinates other than the first this is the definition of the group structure. The
homotopies of `TauCeti.squareSweep`, which only move points of the boundary of the square inside the
boundary, transfer it to the first one.

As a consequence the quotient of `π_{n+2}(Y, B, b)` by the action of `π₁(B, b)` is commutative also
for `n = 0`, although `π₂(Y, B, b)` need not be: reflecting the first coordinate commutes with
concatenation along the second one and inverts classes, so inversion is a homomorphism.

## Main definitions and results

* `TauCeti.SingularCube.relClass`: the class of a singular cube, invariant under homotopies through
  cubes with boundary in `B` (`TauCeti.SingularCube.relClass_congr`).
* `TauCeti.SingularCube.relClass_comp_reflectMap`, `TauCeti.SingularCube.relClass_comp_swap`,
  `TauCeti.SingularCube.relClass_comp_sweep`: reflections, transpositions and sweeps invert classes.
* `TauCeti.SingularCube.relClass_eq_mul`: subdividing a cube.
* `TauCeti.RelHomotopyGroup.commGroupQuotientActionSubgroup`: the quotient of `π_{n+2}(Y, B, b)`
  by the action of `π₁(B, b)` is commutative.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, the group structure on relative homotopy groups, and Section 4.2, the quotient
  `π'ₙ(X, A, x₀)`.
-/

public section

noncomputable section

universe u

open Set Topology
open scoped unitInterval

namespace TauCeti.SingularCube

open RelHomotopyGroup

variable {Y : TopCat.{u}} {B : Set Y} {b : B} {n : ℕ}

/-- **The relative homotopy class of a singular cube.** If the `(n + 2)`-cube `c` of `Y` sends the
boundary of the cube to the subspace `B`, this is its class as a map of pairs, in the
quotient of `π_{n+2}(Y, B, b)` by the action of `π₁(B, b)`. The class of any other cube is trivial
by convention (`TauCeti.SingularCube.relClass_eq_one_of_not_mapsTo`). -/
def relClass (b : B) (c : SingularCube Y (n + 2)) :
    RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩ ⧸
      actionSubgroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩ :=
  freeClass b (c.comp (cubeSplitHomeomorph (n + 1)).symm.toContinuousMap)

theorem relClass_def (b : B) (c : SingularCube Y (n + 2)) :
    relClass b c = freeClass b (c.comp (cubeSplitHomeomorph (n + 1)).symm.toContinuousMap) :=
  (rfl)

variable {c c' : SingularCube Y (n + 2)}

private lemma mapsTo_comp_split (hc : MapsTo c (Cube.boundary (Fin (n + 2))) B) :
    MapsTo (c.comp (cubeSplitHomeomorph (n + 1)).symm.toContinuousMap)
      (Cube.prodBoundary (Fin (n + 1))) B :=
  fun _ hw ↦ hc (cubeSplitHomeomorph_symm_mem_boundary hw)

/-- Singular cubes homotopic through cubes with boundary in `B` have the same class. -/
theorem relClass_congr
    (h : c.HomotopicWith c' fun f ↦ MapsTo f (Cube.boundary (Fin (n + 2))) B) :
    relClass b c = relClass b c' := by
  obtain ⟨F⟩ := h
  exact freeClass_congr ⟨{
    toFun := fun q ↦ F (q.1, (cubeSplitHomeomorph (n + 1)).symm q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun w ↦ F.apply_zero _
    map_one_left := fun w ↦ F.apply_one _
    prop' := fun t ↦ mapsTo_comp_split (F.prop t) }⟩

/-- A cube that does not send the boundary of the cube to `B` has the trivial class, by
convention. -/
theorem relClass_eq_one_of_not_mapsTo (h : ¬ MapsTo c (Cube.boundary (Fin (n + 2))) B) :
    relClass b c = 1 :=
  freeClass_eq_one_of_not_mapsTo fun h' ↦ h fun z hz ↦ by
    simpa using h' (cubeSplitHomeomorph_mem_prodBoundary_iff.2 hz)

/-- If a cube does not send the boundary to `B`, then applying to two coordinates a self-map of the
square that is onto, also on the boundary, gives another such cube, so its class is trivial. -/
private lemma relClass_comp_cubeOnSquare_eq_one (hc : ¬ MapsTo c (Cube.boundary (Fin (n + 2))) B)
    {i j : Fin (n + 2)} (hij : i ≠ j) {S : C(I × I, I × I)} (hS : Function.Surjective S)
    (hS' : SurjOn S squareBoundary squareBoundary) :
    relClass b (c.comp (cubeOnSquare i j S)) = 1 :=
  relClass_eq_one_of_not_mapsTo fun h ↦ hc fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := surjOn_cubeOnSquare hij hS hS' hz
    exact h hw

/-- A cube with a value that is not joined to `b` by a path in `Y` has the trivial class. -/
theorem relClass_eq_one_of_not_joined {z : I^Fin (n + 2)} (h : ¬ Joined (c z) (b : Y)) :
    relClass b c = 1 :=
  freeClass_eq_one_of_not_joined (w := cubeSplitHomeomorph (n + 1) z) (by simpa using h)

/-- A cube with values in `B` has the trivial class. -/
theorem relClass_eq_one_of_range_subset (h : range c ⊆ B) : relClass b c = 1 :=
  freeClass_eq_one_of_range_subset (range_subset_iff.2 fun _ ↦ h ⟨_, rfl⟩)

/-- A degenerate cube has the trivial class: if its boundary goes to `B`, so does the whole cube. -/
theorem relClass_eq_one_of_isDegenerate (hc : c.IsDegenerate) : relClass b c = 1 := by
  by_cases h : MapsTo c (Cube.boundary (Fin (n + 2))) B
  · obtain ⟨i, hi⟩ := isDegenerate_iff.1 hc
    refine relClass_eq_one_of_range_subset (range_subset_iff.2 fun y ↦ ?_)
    rw [← hi.apply_update y 0]
    exact h ⟨i, .inl (Function.update_self ..)⟩
  · exact relClass_eq_one_of_not_mapsTo h

/-! ### Reflections and transpositions of the coordinates -/

private lemma relClass_comp_reflectMap_succ (c : SingularCube Y (n + 2)) (j : Fin (n + 1)) :
    relClass b (c.comp (reflectMap j.succ)) = (relClass b c)⁻¹ := by
  rw [relClass, relClass, ← freeClass_cubeSymmAt j]
  congr 1
  ext w
  simp only [ContinuousMap.comp_apply, cubeSymmAt_apply, reflectMap_apply]
  congr 1
  funext k
  refine k.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) fun k ↦ ?_
  rcases eq_or_ne k j with rfl | hk
  · simp
  · simp [hk]

/-- Applying the reflection of the square to two coordinates reflects the first of them. -/
private lemma cubeOnSquare_squareReflectFst {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    cubeOnSquare i j squareReflectFst = reflectMap i := by
  ext z k
  rcases eq_or_ne k j with rfl | hkj
  · simp [reflectMap_apply, hij.symm]
  rcases eq_or_ne k i with rfl | hki
  · simp [cubeOnSquare_apply_left hij, reflectMap_apply]
  · simp [cubeOnSquare_apply_of_ne hki hkj, reflectMap_apply, hki]

/-- Transposing two coordinates has the same effect on classes as reflecting the first. -/
private lemma relClass_comp_swap_eq_reflectMap (c : SingularCube Y (n + 2)) {i j : Fin (n + 2)}
    (hij : i ≠ j) :
    relClass b (c.comp (cubeOnSquare i j .prodSwap)) = relClass b (c.comp (reflectMap i)) := by
  rw [← cubeOnSquare_squareReflectFst hij]
  by_cases hc : MapsTo c (Cube.boundary (Fin (n + 2))) B
  · exact relClass_congr (homotopicWith_comp_cubeOnSquare hc hij
      (squareSweep_homotopicWith_swap.symm.trans squareSweep_homotopicWith_reflect))
  · rw [relClass_comp_cubeOnSquare_eq_one hc hij Prod.swap_surjective fun x hx ↦
        ⟨x.swap, by simpa [mem_squareBoundary_iff, or_comm, or_assoc, or_left_comm] using hx,
          x.swap_swap⟩,
      relClass_comp_cubeOnSquare_eq_one hc hij (fun x ↦ ⟨(σ x.1, x.2), by simp⟩) fun x hx ↦
        ⟨(σ x.1, x.2), by
          simpa [mem_squareBoundary_iff, or_comm, or_assoc, or_left_comm] using hx, by simp⟩]

/-- **Reflecting a coordinate inverts the class** of a cube. This includes the first coordinate,
which plays a special role in the definition of relative homotopy groups. -/
theorem relClass_comp_reflectMap (c : SingularCube Y (n + 2)) (i : Fin (n + 2)) :
    relClass b (c.comp (reflectMap i)) = (relClass b c)⁻¹ := by
  refine i.cases ?_ (relClass_comp_reflectMap_succ c)
  have h : (0 : Fin (n + 2)) ≠ (0 : Fin (n + 1)).succ := (Fin.succ_ne_zero _).symm
  have hs : cubeOnSquare (0 : Fin (n + 2)) (0 : Fin (n + 1)).succ .prodSwap =
      cubeOnSquare (0 : Fin (n + 1)).succ 0 .prodSwap := by
    ext z : 1
    rw [cubeOnSquare_prodSwap_apply, cubeOnSquare_prodSwap_apply, Equiv.swap_comm]
  rw [← relClass_comp_swap_eq_reflectMap c h, hs, relClass_comp_swap_eq_reflectMap c h.symm,
    relClass_comp_reflectMap_succ]

/-- **Transposing two coordinates inverts the class** of a cube. -/
theorem relClass_comp_swap (c : SingularCube Y (n + 2)) {i j : Fin (n + 2)} (hij : i ≠ j) :
    relClass b (c.comp (cubeOnSquare i j .prodSwap)) = (relClass b c)⁻¹ := by
  rw [relClass_comp_swap_eq_reflectMap c hij, relClass_comp_reflectMap]

/-- **Sweeping two coordinates inverts the class** of a cube. -/
theorem relClass_comp_sweep (c : SingularCube Y (n + 2)) {i j : Fin (n + 2)} (hij : i ≠ j) :
    relClass b (c.comp (cubeOnSquare i j squareSweep)) = (relClass b c)⁻¹ := by
  by_cases hc : MapsTo c (Cube.boundary (Fin (n + 2))) B
  · rw [← relClass_comp_swap c hij]
    exact relClass_congr (homotopicWith_comp_cubeOnSquare hc hij squareSweep_homotopicWith_swap)
  · rw [relClass_comp_cubeOnSquare_eq_one hc hij surjective_squareSweep surjOn_squareSweep,
      relClass_eq_one_of_not_mapsTo hc, inv_one]

/-! ### Commutativity of the quotient -/

/-- The reflection of the distinguished coordinate of a map out of `I × I^N`. -/
private def reflectFst {N : Type*} (g : C(I × (I^N), Y)) : C(I × (I^N), Y) :=
  g.comp ⟨fun w ↦ (σ w.1, w.2), by fun_prop⟩

private lemma reflectFst_apply {N : Type*} (g : C(I × (I^N), Y)) (w : I × I^N) :
    reflectFst g w = g (σ w.1, w.2) :=
  rfl

private lemma mapsTo_reflectFst {N : Type*} {g : C(I × (I^N), Y)}
    (hg : MapsTo g (Cube.prodBoundary N) B) : MapsTo (reflectFst g) (Cube.prodBoundary N) B := by
  refine fun w hw ↦ hg ?_
  rw [Cube.mem_prodBoundary_iff] at hw ⊢
  exact hw.imp_left fun h ↦ h.symm.imp (by simp [·]) (by simp [·])

private lemma freeClass_reflectFst (g : C(I × (I^Fin (n + 1)), Y)) :
    freeClass b (reflectFst g) = (freeClass b g)⁻¹ := by
  let c : SingularCube Y (n + 2) := g.comp (cubeSplitHomeomorph (n + 1)).toContinuousMap
  have hgc : c.comp (cubeSplitHomeomorph (n + 1)).symm.toContinuousMap = g := by
    ext w
    simp [c]
  have := relClass_comp_reflectMap (b := b) c 0
  rw [relClass, relClass, hgc] at this
  rw [← this]
  congr 1
  ext w
  simp [c, reflectFst_apply, reflectMap_apply]

/-- **The quotient of a relative homotopy group by the action of the fundamental group is
commutative**, also in degree two, where the relative homotopy group itself need not be. -/
instance _root_.TauCeti.RelHomotopyGroup.commGroupQuotientActionSubgroup :
    CommGroup (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩ ⧸
      actionSubgroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) where
  mul_comm x y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    have hB (r : RelGenLoop (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) :
        MapsTo r.val (Cube.prodBoundary (Fin (n + 1))) B := by
      have := RelGenLoop.mapsTo_prodBoundary r.property
      rwa [TopPair.range_ofSubset_map] at this
    have h (s : I) (t : I^Fin (n + 1)) :
        q.val (s, Function.update t 0 1) = p.val (s, Function.update t 0 0) :=
      (RelGenLoop.apply_update q s t 0 (.inr rfl)).trans
        (RelGenLoop.apply_update p s t 0 (.inl rfl)).symm
    have h' (s : I) (t : I^Fin (n + 1)) :
        reflectFst q.val (s, Function.update t 0 1) =
          reflectFst p.val (s, Function.update t 0 0) := h (σ s) t
    -- Reflecting the distinguished coordinate commutes with concatenation along another one, so
    -- inversion is a homomorphism.
    have key : reflectFst (cubeTransAt 0 q.val p.val h) =
        cubeTransAt 0 (reflectFst q.val) (reflectFst p.val) h' := by
      ext w
      simp only [reflectFst_apply, cubeTransAt_apply]
    have := congrArg (freeClass b) key
    rw [freeClass_reflectFst, freeClass_cubeTransAt 0 (hB q) (hB p),
      freeClass_cubeTransAt 0 (mapsTo_reflectFst (hB q)) (mapsTo_reflectFst (hB p)),
      freeClass_reflectFst, freeClass_reflectFst, ← mul_inv_rev, inv_inj,
      freeClass_coe, freeClass_coe] at this
    exact this

/-! ### Subdividing a cube -/

private lemma mapsTo_comp_cubeLeftHalf (hc : MapsTo c (Cube.boundary (Fin (n + 2))) B)
    {k : Fin (n + 2)} (hk : ∀ z, (z k : ℝ) = 1 / 2 → c z ∈ B) :
    MapsTo (c.comp (cubeLeftHalf k)) (Cube.boundary (Fin (n + 2))) B := by
  rintro z ⟨i, hi⟩
  rcases eq_or_ne i k with rfl | hik
  · rcases hi with hi | hi
    · exact hc ⟨i, .inl (Subtype.ext (by simp [hi]))⟩
    · exact hk _ (by simp [hi])
  · exact hc ⟨i, by rwa [cubeLeftHalf_apply_of_ne hik]⟩

private lemma mapsTo_comp_cubeRightHalf (hc : MapsTo c (Cube.boundary (Fin (n + 2))) B)
    {k : Fin (n + 2)} (hk : ∀ z, (z k : ℝ) = 1 / 2 → c z ∈ B) :
    MapsTo (c.comp (cubeRightHalf k)) (Cube.boundary (Fin (n + 2))) B := by
  rintro z ⟨i, hi⟩
  rcases eq_or_ne i k with rfl | hik
  · rcases hi with hi | hi
    · exact hk _ (by simp [hi])
    · exact hc ⟨i, .inr (Subtype.ext (by norm_num [hi]))⟩
  · exact hc ⟨i, by rwa [cubeRightHalf_apply_of_ne hik]⟩

private lemma cubeLeftHalf_comp_perm {m : ℕ} (e : Equiv.Perm (Fin m)) (k : Fin m) (z : I^Fin m) :
    cubeLeftHalf (e k) z ∘ e = cubeLeftHalf k (z ∘ e) := by
  funext l
  rcases eq_or_ne l k with rfl | hl
  · exact Subtype.ext (by simp)
  · simp [hl]

private lemma cubeRightHalf_comp_perm {m : ℕ} (e : Equiv.Perm (Fin m)) (k : Fin m) (z : I^Fin m) :
    cubeRightHalf (e k) z ∘ e = cubeRightHalf k (z ∘ e) := by
  funext l
  rcases eq_or_ne l k with rfl | hl
  · exact Subtype.ext (by simp)
  · simp [hl]

private lemma cubeLeftHalf_cons_update {j : Fin (n + 1)} {u v : I} (h : (u : ℝ) / 2 = v) (s : I)
    (t : I^Fin (n + 1)) :
    cubeLeftHalf j.succ (Fin.cons s (Function.update t j u) : I^Fin (n + 2)) =
      Fin.cons s (Function.update t j v) := by
  funext k
  rcases eq_or_ne k j.succ with rfl | hk
  · exact Subtype.ext (by simp [h])
  · rw [cubeLeftHalf_apply_of_ne hk]
    refine k.cases (by simp) (fun k hk ↦ ?_) hk
    simp [(Fin.succ_injective _).ne_iff.1 hk]

private lemma cubeRightHalf_cons_update {j : Fin (n + 1)} {u v : I} (h : ((u : ℝ) + 1) / 2 = v)
    (s : I) (t : I^Fin (n + 1)) :
    cubeRightHalf j.succ (Fin.cons s (Function.update t j u) : I^Fin (n + 2)) =
      Fin.cons s (Function.update t j v) := by
  funext k
  rcases eq_or_ne k j.succ with rfl | hk
  · exact Subtype.ext (by simp [h])
  · rw [cubeRightHalf_apply_of_ne hk]
    refine k.cases (by simp) (fun k hk ↦ ?_) hk
    simp [(Fin.succ_injective _).ne_iff.1 hk]

private lemma relClass_eq_mul_succ (hc : MapsTo c (Cube.boundary (Fin (n + 2))) B)
    (j : Fin (n + 1)) (hj : ∀ z, (z j.succ : ℝ) = 1 / 2 → c z ∈ B) :
    relClass b c =
      relClass b (c.comp (cubeLeftHalf j.succ)) * relClass b (c.comp (cubeRightHalf j.succ)) := by
  have he (x : I × I^Fin (n + 1)) :
      (cubeSplitHomeomorph (n + 1)).symm.toContinuousMap x = Fin.cons x.1 x.2 :=
    cubeSplitHomeomorph_symm_apply x
  have h (s : I) (t : I^Fin (n + 1)) :
      (c.comp (cubeLeftHalf j.succ)).comp (cubeSplitHomeomorph (n + 1)).symm.toContinuousMap
          (s, Function.update t j 1) =
        (c.comp (cubeRightHalf j.succ)).comp (cubeSplitHomeomorph (n + 1)).symm.toContinuousMap
          (s, Function.update t j 0) := by
    simp only [ContinuousMap.comp_apply, he]
    rw [cubeLeftHalf_cons_update (v := ⟨1 / 2, by norm_num, by norm_num⟩) (by simp),
      cubeRightHalf_cons_update (v := ⟨1 / 2, by norm_num, by norm_num⟩) (by simp)]
  rw [mul_comm, relClass_def b (c.comp (cubeLeftHalf _)), relClass_def b (c.comp (cubeRightHalf _)),
    ← freeClass_cubeTransAt j (mapsTo_comp_split (mapsTo_comp_cubeLeftHalf hc hj))
      (mapsTo_comp_split (mapsTo_comp_cubeRightHalf hc hj)) h, relClass]
  congr 1
  ext w
  have hw := (w.2 j).property
  rw [cubeTransAt_apply]
  simp only [ContinuousMap.comp_apply, he]
  split_ifs with hj'
  · rw [cubeLeftHalf_cons_update (v := w.2 j), Function.update_eq_self]
    rw [projIcc_of_mem _ ⟨by linarith [hw.1], by linarith⟩]
    ring
  · rw [cubeRightHalf_cons_update (v := w.2 j), Function.update_eq_self]
    rw [projIcc_of_mem _ ⟨by linarith, by linarith [hw.2]⟩]
    ring

/-- **Subdividing a cube.** If a cube with boundary in `B` also sends the wall `z k = 1 / 2` to `B`,
its class is the product of the classes of its two halves. -/
theorem relClass_eq_mul (hc : MapsTo c (Cube.boundary (Fin (n + 2))) B)
    (k : Fin (n + 2)) (hk : ∀ z, (z k : ℝ) = 1 / 2 → c z ∈ B) :
    relClass b c =
      relClass b (c.comp (cubeLeftHalf k)) * relClass b (c.comp (cubeRightHalf k)) := by
  induction k using Fin.cases with
  | succ j => exact relClass_eq_mul_succ hc j hk
  | zero =>
    -- Transpose the first two coordinates.
    let τ := cubeOnSquare (0 : Fin (n + 2)) (0 : Fin (n + 1)).succ .prodSwap
    have h01 : (0 : Fin (n + 2)) ≠ (0 : Fin (n + 1)).succ := (Fin.succ_ne_zero _).symm
    have hτ (z : Fin (n + 2) → I) : τ z = z ∘ Equiv.swap 0 (0 : Fin (n + 1)).succ :=
      cubeOnSquare_prodSwap_apply _ _ z
    have hcτ : MapsTo (c.comp τ) (Cube.boundary (Fin (n + 2))) B :=
      hc.comp (mapsTo_cubeOnSquare h01 fun x hx ↦ by
        simp only [mem_squareBoundary_iff, ContinuousMap.prodSwap_apply] at hx ⊢
        tauto)
    have hl : (c.comp τ).comp (cubeLeftHalf (0 : Fin (n + 1)).succ) =
        (c.comp (cubeLeftHalf 0)).comp τ := by
      ext z
      simp only [ContinuousMap.comp_apply, hτ, ← cubeLeftHalf_comp_perm, Equiv.swap_apply_left]
    have hr : (c.comp τ).comp (cubeRightHalf (0 : Fin (n + 1)).succ) =
        (c.comp (cubeRightHalf 0)).comp τ := by
      ext z
      simp only [ContinuousMap.comp_apply, hτ, ← cubeRightHalf_comp_perm, Equiv.swap_apply_left]
    have := relClass_eq_mul_succ (b := b) hcτ 0 fun z hz ↦ hk _ (by simpa [hτ] using hz)
    rwa [hl, hr, relClass_comp_swap _ h01, relClass_comp_swap _ h01, relClass_comp_swap _ h01,
      ← mul_inv, inv_inj] at this

end TauCeti.SingularCube
