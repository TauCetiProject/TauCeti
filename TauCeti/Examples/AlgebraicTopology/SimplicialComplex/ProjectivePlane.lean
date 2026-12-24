/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# The six-vertex projective plane is a combinatorial surface but not a combinatorial sphere

`K` is the six-vertex triangulation of the real projective plane on `Fin 6`, with `10`
triangles, every pair of vertices an edge. Every vertex link is a pentagon, a combinatorial
`1`-sphere obtained from a triangle by two stellar moves (`isCombinatorialSphere_link`), so `K` is
a combinatorial `2`-manifold (`isCombinatorialManifold`) without boundary
(`manifoldBoundary_eq_bot`).

It is not a combinatorial `2`-sphere (`not_isCombinatorialSphere`). The edge loop
`z = [12] + [23] - [13]` is a `1`-cycle, and the mod-`2` cocycle supported on the edges
`{0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 5}` vanishes on every boundary but takes the value `1` on
`z`, so `z` is not a boundary and the first ordered simplicial homology of `K` over `ℤ` is nonzero
(`not_isZero_orderedSimplicialHomology_one`). If `K` were a combinatorial `2`-sphere, its
realization would be homeomorphic to the `2`-sphere, hence simply connected, so its first
singular homology over `ℤ` would vanish by the Hurewicz theorem
(`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`), and with it the ordered simplicial homology
(`orderedSimplicialHomologyIsoSingularHomology`).
-/

public section

open PreAbstractSimplicialComplex Finsupp TauCeti CategoryTheory CategoryTheory.Limits

namespace TauCeti.ProjectivePlane

/-- The `10` triangles of the six-vertex projective plane. -/
abbrev triangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}, {1, 2, 4}, {2, 3, 5}, {1, 3, 4},
    {2, 4, 5}, {1, 3, 5}}

/-- The six-vertex projective plane. -/
abbrev K : _root_.AbstractSimplicialComplex (Fin 6) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators (triangles : Set (Finset (Fin 6))) fun v => by
    simp only [Finset.mem_coe]
    revert v
    decide

theorem mem_K {σ : Finset (Fin 6)} :
    σ ∈ K.toPreAbstractSimplicialComplex ↔ σ.Nonempty ∧ ∃ t ∈ triangles, σ ⊆ t := by
  rw [TauCeti.AbstractSimplicialComplex.toPreAbstractSimplicialComplex_ofGenerators,
    TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators]
  simp only [Finset.mem_coe]

/-- A pentagon `a b c d e`, obtained from the triangle `a c d` by starring the edge `{a, c}` at
`b` and then the edge `{d, a}` at `e`, is a combinatorial `1`-sphere. -/
private theorem isCombinatorialSphere_of_eq_pentagon
    {L : _root_.PreAbstractSimplicialComplex (Fin 6)} {a b c d e : Fin 6}
    (hL : L = stellarSubdivision (stellarSubdivision (simplexBoundary {a, c, d}) {a, c} b) {d, a} e)
    (h₁ : ({a, c, d} : Finset (Fin 6)).card = 1 + 2)
    (h₂ : ({a, c} : Finset (Fin 6)) ∈ simplexBoundary {a, c, d})
    (h₃ : ({b} : Finset (Fin 6)) ∉ simplexBoundary {a, c, d})
    (h₄ : ({d, a} : Finset (Fin 6)) ∈ stellarSubdivision (simplexBoundary {a, c, d}) {a, c} b)
    (h₅ : ({e} : Finset (Fin 6)) ∉ stellarSubdivision (simplexBoundary {a, c, d}) {a, c} b) :
    IsCombinatorialSphere L 1 := by
  rw [hL]
  exact ((isCombinatorialSphere_simplexBoundary h₁).stellarSubdivision h₂ h₃).stellarSubdivision
    h₄ h₅

/-- **Every vertex link of the projective plane is a pentagon, a combinatorial `1`-sphere.** -/
theorem isCombinatorialSphere_link (v : Fin 6) :
    IsCombinatorialSphere (link K.toPreAbstractSimplicialComplex {v}) 1 := by
  fin_cases v
  · refine isCombinatorialSphere_of_eq_pentagon (a := 1) (b := 2) (c := 3) (d := 4) (e := 5)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 2) (c := 4) (d := 3) (e := 5)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 1) (c := 4) (d := 5) (e := 3)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 2) (c := 5) (d := 1) (e := 4)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 3) (c := 1) (d := 2) (e := 5)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 1) (c := 3) (d := 2) (e := 4)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide

/-- **The six-vertex projective plane is a combinatorial `2`-manifold.** -/
theorem isCombinatorialManifold : IsCombinatorialManifold K.toPreAbstractSimplicialComplex 2 :=
  isCombinatorialManifold_succ_iff.mpr fun v _ => Or.inl (isCombinatorialSphere_link v)

/-- The six-vertex projective plane has no boundary. -/
theorem manifoldBoundary_eq_bot : manifoldBoundary K.toPreAbstractSimplicialComplex = ⊥ :=
  isCombinatorialManifold.manifoldBoundary_eq_bot_iff.mpr fun v _ => isCombinatorialSphere_link v

/-! ### A non-bounding edge loop -/

open _root_.AbstractSimplicialComplex in
/-- The boundary of an edge `{a, b}` with `a < b` is `[b] - [a]`. -/
theorem boundary_single_edge (c : RealizationCell K 1) {a b : Fin 6} (hab : a < b)
    (hc : c.val.val = {a, b}) (r : ℤ) :
    OrderedSimplicialChain.boundary ℤ 0 (single c r) =
      single (RealizationCell.vertex K b) r - single (RealizationCell.vertex K a) r := by
  have key : ∀ a b x y : Fin 6, a < b → (x = a ∨ x = b) → (y = a ∨ y = b) → x < y →
      x = a ∧ y = b := by decide
  have m0 := c.vertexEmbedding_mem 0
  have m1 := c.vertexEmbedding_mem 1
  rw [hc, Finset.mem_insert, Finset.mem_singleton] at m0 m1
  obtain ⟨e0, e1⟩ := key a b _ _ hab m0 m1
    (c.strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide))
  have erase : ∀ a b : Fin 6, a < b →
      ({a, b} : Finset (Fin 6)).erase a = {b} ∧ ({a, b} : Finset (Fin 6)).erase b = {a} := by
    decide
  have hf0 : c.face 0 = RealizationCell.vertex K b := RealizationCell.ext (by
    rw [RealizationCell.face_val, RealizationCell.vertex_val, e0, hc, (erase a b hab).1])
  have hf1 : c.face 1 = RealizationCell.vertex K a := RealizationCell.ext (by
    rw [RealizationCell.face_val, RealizationCell.vertex_val, e1, hc, (erase a b hab).2])
  rw [OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
  simp [sub_eq_add_neg]

/-- The edge `{1, 2}`. -/
abbrev e₁₂ : _root_.AbstractSimplicialComplex.RealizationCell K 1 :=
  ⟨⟨{1, 2}, mem_K.mpr (by decide)⟩, by decide⟩

/-- The edge `{2, 3}`. -/
abbrev e₂₃ : _root_.AbstractSimplicialComplex.RealizationCell K 1 :=
  ⟨⟨{2, 3}, mem_K.mpr (by decide)⟩, by decide⟩

/-- The edge `{1, 3}`. -/
abbrev e₁₃ : _root_.AbstractSimplicialComplex.RealizationCell K 1 :=
  ⟨⟨{1, 3}, mem_K.mpr (by decide)⟩, by decide⟩

/-- The edge loop `[12] + [23] - [13]`, which bounds no triangle of `K`. -/
noncomputable abbrev z : OrderedSimplicialChain K ℤ 1 :=
  single e₁₂ 1 + single e₂₃ 1 - single e₁₃ 1

/-- The edge loop is a cycle. -/
theorem boundary_z : OrderedSimplicialChain.boundary ℤ 0 z = 0 := by
  rw [map_sub, map_add, boundary_single_edge e₁₂ (by decide) rfl,
    boundary_single_edge e₂₃ (by decide) rfl, boundary_single_edge e₁₃ (by decide) rfl]
  abel

/-- The mod-`2` cochain: `1` on the edges `{0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 5}`. -/
def w (s : Finset (Fin 6)) : ZMod 2 :=
  if s ∈ ({{0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 5}} : Finset (Finset (Fin 6))) then 1 else 0

/-- Evaluation of the mod-`2` cochain on integral `1`-chains. -/
noncomputable def φ : OrderedSimplicialChain K ℤ 1 →+ ZMod 2 :=
  Finsupp.liftAddHom fun c => (AddMonoidHom.mulRight (w c.val.val)).comp (Int.castAddHom (ZMod 2))

theorem φ_single (c : _root_.AbstractSimplicialComplex.RealizationCell K 1) (a : ℤ) :
    φ (single c a) = (a : ZMod 2) * w c.val.val := by
  simp [φ]

/-- The cochain is a cocycle: it vanishes on the boundary of every triangle. -/
theorem φ_boundary_single (t : _root_.AbstractSimplicialComplex.RealizationCell K 2) (a : ℤ) :
    φ (OrderedSimplicialChain.boundary ℤ 1 (single t a)) = 0 := by
  have hcocycle : ∀ T ∈ triangles, ∑ v ∈ T, w (T.erase v) = 0 := by decide
  obtain ⟨-, T, hT, htT⟩ := mem_K.mp t.val.property
  have htT' : t.val.val = T := Finset.eq_of_subset_of_card_le htT (by
    rw [t.property]
    clear htT
    revert hT
    revert T
    decide)
  rw [OrderedSimplicialChain.boundary_single, map_sum]
  simp only [smul_single, smul_eq_mul, φ_single, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, show (-1 : ZMod 2) = 1 from rfl, one_pow, one_mul,
    _root_.AbstractSimplicialComplex.RealizationCell.face_val]
  rw [← Finset.mul_sum]
  have hsum : ∑ j : Fin 3, w (t.val.val.erase (t.vertexEmbedding j)) =
      ∑ v ∈ t.val.val, w (t.val.val.erase v) := by
    rw [← t.image_vertexEmbedding, Finset.sum_image fun i _ j _ hij =>
      t.vertexEmbedding.injective hij]
  rw [hsum, htT', hcocycle T hT, mul_zero]

theorem φ_boundary (y : OrderedSimplicialChain K ℤ 2) :
    φ (OrderedSimplicialChain.boundary ℤ 1 y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single t a => exact φ_boundary_single t a

theorem φ_z : φ z = 1 := by
  rw [map_sub, map_add, φ_single, φ_single, φ_single]
  decide

/-- **The edge loop is not a boundary.** -/
theorem not_exists_boundary_eq_z : ¬ ∃ y, OrderedSimplicialChain.boundary ℤ 1 y = z := by
  rintro ⟨y, hy⟩
  have h := φ_boundary y
  rw [hy, φ_z] at h
  exact one_ne_zero h

/-- **The first ordered simplicial homology of the projective plane is nonzero.** -/
theorem not_isZero_orderedSimplicialHomology_one :
    ¬ IsZero ((orderedSimplicialChainComplex K ℤ).homology 1) := by
  intro hZ
  have hex := (HomologicalComplex.exactAt_iff_isZero_homology _ 1).mpr hZ
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)] at hex
  have hall := (exact_orderedSimplicialChainComplex_d_iff ℤ (n := 1)
    (g := (orderedSimplicialChainComplex K ℤ).d 1 0)
    (HomologicalComplex.d_comp_d _ _ _ _) (eqToIso (orderedSimplicialChainComplex_X ℤ 0))
    (g' := OrderedSimplicialChain.boundary ℤ 0) (by simp)).mp hex
  exact not_exists_boundary_eq_z (hall z boundary_z)

/-! ### Not a combinatorial sphere -/

/-- If the projective plane were a combinatorial `2`-sphere, its first ordered simplicial
homology would vanish: its realization would be a simply connected `2`-sphere, whose first
singular homology vanishes by the Hurewicz theorem. -/
theorem isZero_orderedSimplicialHomology_one_of_isCombinatorialSphere
    (h : IsCombinatorialSphere K.toPreAbstractSimplicialComplex 2) :
    IsZero ((orderedSimplicialChainComplex K ℤ).homology 1) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_sphere (A := K) le_rfl
  let r : _root_.AbstractSimplicialComplex.Realization K ≃ₜ
      {x : _root_.AbstractSimplicialComplex.Realization K //
        x.val.support ∈ K.toPreAbstractSimplicialComplex} :=
    { toFun := fun x => ⟨x, _root_.AbstractSimplicialComplex.support_mem K x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtypeVal }
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    simplyConnectedSpace_sphere_of_lt_finrank (by simp) 0 zero_le_one
  have : SimplyConnectedSpace (_root_.AbstractSimplicialComplex.Realization K) :=
    (r.trans e).toHomotopyEquiv.simplyConnectedSpace
  have : PathConnectedSpace (TopCat.of (_root_.AbstractSimplicialComplex.Realization K)) :=
    inferInstanceAs (PathConnectedSpace (_root_.AbstractSimplicialComplex.Realization K))
  let x₀ : TopCat.of (_root_.AbstractSimplicialComplex.Realization K) :=
    _root_.AbstractSimplicialComplex.vertex K 0
  have hA : Subsingleton (Group.Abelianization (FundamentalGroup
      (TopCat.of (_root_.AbstractSimplicialComplex.Realization K)) x₀)) :=
    QuotientGroup.mk_surjective.subsingleton
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup
      (TopCat.of (_root_.AbstractSimplicialComplex.Realization K)) x₀))) := hA
  have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (_root_.AbstractSimplicialComplex.Realization K))) :=
    (HurewiczOne.hurewiczHomologyAddEquiv x₀ (RingEquiv.refl ℤ)).symm.injective.subsingleton
  exact (ModuleCat.isZero_of_subsingleton _).of_iso
    (orderedSimplicialHomologyIsoSingularHomology K ℤ 1)

/-- **The six-vertex projective plane is not a combinatorial `2`-sphere.** -/
theorem not_isCombinatorialSphere : ¬ IsCombinatorialSphere K.toPreAbstractSimplicialComplex 2 :=
  fun h => not_isZero_orderedSimplicialHomology_one
    (isZero_orderedSimplicialHomology_one_of_isCombinatorialSphere h)

end TauCeti.ProjectivePlane
