/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.Pre.Basic
public import TauCeti.GroupTheory.GraphOfGroups.Presentation
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-!
# The fundamental group of a pre-graph of groups relative to a set of edges

For a pre-graph of groups `𝔸` over a Serre graph `Γ` and a set `T` of darts of `Γ`, the group
`π₁(𝔸, T)` is defined by the same presentation as `TauCeti.GraphOfGroups.π₁Tree`: the quotient
of the free product of the vertex groups `A_v` and the free group on the darts of `Γ` by the
relations `rev e = e⁻¹`, `e ω_e(c) e⁻¹ = α_e(c)`, and `e = 1` for `e ∈ T`, with no injectivity
assumption on `ω_e` or `α_e`.

This file provides the full universal property (`lift`, `conjLift`, `homEquiv`), untwisted and
twisted functoriality (`map`, `mapEquiv`, `twistedMap`, `twistedMapEquiv` for Bass's morphisms
over the identity of `Γ`), the canonical identification `equivOfGraphOfGroups` with
`TauCeti.GraphOfGroups.π₁Tree` when `𝔸` comes from a `GraphOfGroups`, and the degenerate cases
(one-vertex graphs without edges, trivial vertex groups, trivial edge groups, and generation by
vertex groups when every geometric edge meets `T`), and, from presentations of the vertex
groups and generating sets of the edge groups, a presentation of `π₁(𝔸, T)` on the vertex and
dart generators (`Presentation.equivπ₁Tree`).

## Main definitions

* `TauCeti.PreGraphOfGroups.π₁Tree`: the group `π₁(𝔸, T)`.
* `TauCeti.PreGraphOfGroups.π₁Tree.of`, `TauCeti.PreGraphOfGroups.π₁Tree.edge`: the canonical
  homomorphisms from vertex groups and dart generators.
* `TauCeti.PreGraphOfGroups.π₁Tree.lift`, `TauCeti.PreGraphOfGroups.π₁Tree.conjLift`,
  `TauCeti.PreGraphOfGroups.π₁Tree.homEquiv`: the universal property.
* `TauCeti.PreGraphOfGroups.π₁Tree.map`, `TauCeti.PreGraphOfGroups.π₁Tree.mapEquiv`:
  functoriality for morphisms and isomorphisms over the identity of `Γ`.
* `TauCeti.PreGraphOfGroups.π₁Tree.twistedMap`,
  `TauCeti.PreGraphOfGroups.π₁Tree.twistedMapEquiv`: functoriality for twisted morphisms and
  twisted isomorphisms at a spanning tree and base vertex.
* `TauCeti.PreGraphOfGroups.π₁Tree.equivOfGraphOfGroups`: identification with
  `TauCeti.GraphOfGroups.π₁Tree`.
* `TauCeti.PreGraphOfGroups.Presentation`: presentation data of a pre-graph of groups
  (presentations of the vertex groups, generating sets of the edge groups, and words for the
  edge homomorphisms on those generators).
* `TauCeti.PreGraphOfGroups.Presentation.equivπ₁Tree`: the presentation of `π₁(𝔸, T)` on
  the vertex generators and the dart generators, obtained from presentation data.

## References

* H. Bass, *Covering theory for graphs of groups*, J. Pure Appl. Algebra 89 (1993), §2.
* R. Geoghegan, *Topological Methods in Group Theory*, Graduate Texts in Mathematics 243,
  Springer, 2008, Appendix to Section 6.2.
-/

public section

universe u v w x w₁ x₁ w₂ x₂ w₃ x₃ y

namespace TauCeti.PreGraphOfGroups

variable {Γ : SerreGraph.{u, v}} (𝔸 : PreGraphOfGroups.{u, v, w, x} Γ)

/-- The free product of the vertex groups of `𝔸` with the free group on the darts of `Γ`. -/
abbrev π₁TreeCover : Type (max u v w) :=
  Monoid.Coprod (Monoid.CoprodI 𝔸.vertexGroup) (FreeGroup Γ.E)

/-- The defining relators of `π₁(𝔸, T)` in `π₁TreeCover 𝔸`: `rev e * e`,
`e ω_e(c) e⁻¹ α_e(c)⁻¹`, and `e` for `e ∈ T`. -/
def π₁TreeRels (T : Set Γ.E) : Set 𝔸.π₁TreeCover :=
  Set.range (fun e : Γ.E =>
      Monoid.Coprod.inr (FreeGroup.of (Γ.rev e)) * Monoid.Coprod.inr (FreeGroup.of e)) ∪
    Set.range (fun p : Σ e : Γ.E, 𝔸.edgeGroup (Γ.toGeomEdge e) =>
      Monoid.Coprod.inr (FreeGroup.of p.1) *
          Monoid.Coprod.inl (Monoid.CoprodI.of (𝔸.ω p.1 p.2)) *
          (Monoid.Coprod.inr (FreeGroup.of p.1))⁻¹ *
        (Monoid.Coprod.inl (Monoid.CoprodI.of (𝔸.α p.1 p.2)))⁻¹) ∪
    (fun e => Monoid.Coprod.inr (FreeGroup.of e)) '' T

/-- The fundamental group `π₁(𝔸, T)` of a pre-graph of groups `𝔸` relative to a set `T` of
darts. -/
def π₁Tree (T : Set Γ.E) : Type (max u v w) :=
  𝔸.π₁TreeCover ⧸ Subgroup.normalClosure (𝔸.π₁TreeRels T)
deriving Group

namespace π₁Tree

variable {𝔸} {T : Set Γ.E}

/-- The quotient map from the free product onto `π₁(𝔸, T)`. -/
def mk : 𝔸.π₁TreeCover →* π₁Tree 𝔸 T :=
  QuotientGroup.mk' _

theorem mk_surjective : Function.Surjective (mk : 𝔸.π₁TreeCover →* π₁Tree 𝔸 T) :=
  QuotientGroup.mk'_surjective _

@[simp] theorem mk_eq_one_iff {r : 𝔸.π₁TreeCover} :
    (mk r : π₁Tree 𝔸 T) = 1 ↔ r ∈ Subgroup.normalClosure (𝔸.π₁TreeRels T) :=
  QuotientGroup.eq_one_iff r

theorem mk_eq_one_of_mem {r : 𝔸.π₁TreeCover} (hr : r ∈ 𝔸.π₁TreeRels T) :
    (mk r : π₁Tree 𝔸 T) = 1 :=
  mk_eq_one_iff.2 (Subgroup.subset_normalClosure hr)

variable (T) in
/-- The homomorphism from the vertex group `A_v` to `π₁(𝔸, T)`. -/
def of (v : Γ.V) : 𝔸.vertexGroup v →* π₁Tree 𝔸 T :=
  mk.comp (Monoid.Coprod.inl.comp Monoid.CoprodI.of)

variable (T) in
/-- The element of `π₁(𝔸, T)` given by a dart `e`. -/
def edge (e : Γ.E) : π₁Tree 𝔸 T :=
  mk (Monoid.Coprod.inr (FreeGroup.of e))

/-- The homomorphisms `A_v →* π₁(𝔸, T)` do not see transport along an equality of vertices. -/
theorem of_cast {v v' : Γ.V} (h : v = v') (a : 𝔸.vertexGroup v) :
    of T v' (MulEquiv.cast (M := 𝔸.vertexGroup) h a) = of T v a := by
  subst h
  rfl

/-- Reversing a dart inverts its element: `rev e = e⁻¹`. -/
@[simp] theorem edge_rev (e : Γ.E) : (edge T (Γ.rev e) : π₁Tree 𝔸 T) = (edge T e)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    simpa only [edge, map_mul] using
      mk_eq_one_of_mem (T := T) (Or.inl (Or.inl ⟨e, rfl⟩))

/-- The defining relation of an edge: `e ω_e(c) e⁻¹ = α_e(c)`. -/
theorem edge_mul_of_ω_mul_edge_inv (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    edge T e * of T (Γ.tgt e) (𝔸.ω e c) * (edge T e)⁻¹ = of T (Γ.src e) (𝔸.α e c) :=
  mul_inv_eq_one.1 <| by
    simpa only [edge, of, MonoidHom.comp_apply, map_mul, map_inv] using
      mk_eq_one_of_mem (T := T) (Or.inl (Or.inr ⟨⟨e, c⟩, rfl⟩))

/-- The defining relation of an edge, in the form `e ω_e(c) = α_e(c) e`. -/
theorem edge_mul_of_ω (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    edge T e * of T (Γ.tgt e) (𝔸.ω e c) = of T (Γ.src e) (𝔸.α e c) * edge T e := by
  rw [← edge_mul_of_ω_mul_edge_inv, inv_mul_cancel_right]

/-- The darts of `T` are trivial in `π₁(𝔸, T)`. -/
@[simp] theorem edge_eq_one {e : Γ.E} (he : e ∈ T) : (edge T e : π₁Tree 𝔸 T) = 1 :=
  mk_eq_one_of_mem (Or.inr ⟨e, he, rfl⟩)

/-- A dart whose reverse lies in `T` is trivial in `π₁(𝔸, T)`. -/
@[simp] theorem edge_eq_one_of_rev_mem {e : Γ.E} (he : Γ.rev e ∈ T) :
    (edge T e : π₁Tree 𝔸 T) = 1 := by
  rw [← inv_inv (edge T e), ← edge_rev, edge_eq_one he, inv_one]

/-- Two homomorphisms out of `π₁(𝔸, T)` agree when they agree on every vertex group and on every
dart. -/
@[ext high]
theorem hom_ext {M : Type*} [Monoid M] {f g : π₁Tree 𝔸 T →* M}
    (hof : ∀ v, f.comp (of T v) = g.comp (of T v)) (hedge : ∀ e, f (edge T e) = g (edge T e)) :
    f = g :=
  (MonoidHom.cancel_right mk_surjective).1 <|
    Monoid.Coprod.hom_ext (Monoid.CoprodI.ext_hom _ _ hof) (FreeGroup.ext_hom _ _ hedge)

/-! ### Universal property: `lift`, `conjLift`, and `homEquiv` -/

section Lift

variable {H : Type*} [Group H]

/-- The universal property of `π₁(𝔸, T)`: homomorphisms `φ_v : A_v →* H` and elements
`h_e ∈ H` with `h_e = 1` for `e ∈ T`, `h_{rev e} = h_e⁻¹` and `h_e φ(ω_e c) h_e⁻¹ = φ(α_e c)`
define a homomorphism `π₁(𝔸, T) →* H`. -/
def lift (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H) (hT : ∀ e ∈ T, h e = 1)
    (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
    (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c)) :
    π₁Tree 𝔸 T →* H :=
  QuotientGroup.lift _ (Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift h)) <|
    Subgroup.normalClosure_le_normal <| by
      rintro _ ((⟨e, rfl⟩ | ⟨⟨e, c⟩, rfl⟩) | ⟨e, he, rfl⟩)
      · simp [hrev]
      · simp [hrel]
      · simp [hT e he]

section lift

variable (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H) (hT : ∀ e ∈ T, h e = 1)
  (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
  (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c))

@[simp] theorem lift_mk (r : 𝔸.π₁TreeCover) :
    lift φ h hT hrev hrel (mk r) =
      Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift h) r :=
  QuotientGroup.lift_mk' ..

@[simp] theorem lift_of (v : Γ.V) (a : 𝔸.vertexGroup v) :
    lift φ h hT hrev hrel (of T v a) = φ v a := by
  simp [of]

@[simp] theorem lift_comp_of (v : Γ.V) : (lift φ h hT hrev hrel).comp (of T v) = φ v :=
  MonoidHom.ext (lift_of φ h hT hrev hrel v)

@[simp] theorem lift_edge (e : Γ.E) : lift φ h hT hrev hrel (edge T e) = h e := by
  simp [edge]

/-- The range of `lift φ h` is generated by the ranges of the `φ_v` and the elements `h_e`. -/
@[simp] theorem range_lift :
    (lift φ h hT hrev hrel).range = (⨆ v, (φ v).range) ⊔ Subgroup.closure (Set.range h) := by
  refine le_antisymm ?_ (sup_le (iSup_le fun v => ?_) (Subgroup.closure_le _ |>.2 ?_))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := mk_surjective x
    rw [lift_mk, ← Monoid.CoprodI.range_eq_iSup, ← FreeGroup.range_lift_eq_closure,
      ← Monoid.Coprod.range_lift]
    exact ⟨r, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨of T v a, lift_of ..⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨edge T e, lift_edge ..⟩

end lift

section conjLift

/-- Conjugating a family `(φ_v, h_e)` that satisfies the reversal and edge relations by elements
`g_v ∈ H` gives a homomorphism `π₁(𝔸, T) →* H` sending `a ∈ A_v` to `g_v φ_v(a) g_v⁻¹` and the dart
`e` to `g_{src e} h_e g_{tgt e}⁻¹`, as soon as these conjugated dart elements are trivial on `T`. -/
def conjLift (g : Γ.V → H) (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H)
    (hT : ∀ e ∈ T, g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹ = 1) (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
    (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c)) :
    π₁Tree 𝔸 T →* H :=
  lift (fun v => (MulAut.conj (g v)).toMonoidHom.comp (φ v))
    (fun e => g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹) hT (fun e => by simp [hrev, mul_assoc])
    (fun e c => by simp [← hrel e c, mul_assoc])

variable (g : Γ.V → H) (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H)
  (hT : ∀ e ∈ T, g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹ = 1) (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
  (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c))

@[simp] theorem conjLift_of (v : Γ.V) (a : 𝔸.vertexGroup v) :
    conjLift g φ h hT hrev hrel (of T v a) = g v * φ v a * (g v)⁻¹ := by
  simp [conjLift]

@[simp] theorem conjLift_comp_of (v : Γ.V) :
    (conjLift g φ h hT hrev hrel).comp (of T v) = (MulAut.conj (g v) : H →* H).comp (φ v) := by
  ext a
  simp

@[simp] theorem conjLift_edge (e : Γ.E) :
    conjLift g φ h hT hrev hrel (edge T e) = g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹ := by
  simp [conjLift]

end conjLift

variable (𝔸 T H) in
/-- Homomorphisms `π₁(𝔸, T) →* H` correspond to families of homomorphisms `φ_v : A_v →* H`
together with elements `h_e ∈ H` such that `h_e = 1` for `e ∈ T`, `h_{rev e} = h_e⁻¹` and
`h_e φ(ω_e c) h_e⁻¹ = φ(α_e c)`. -/
def homEquiv :
    (π₁Tree 𝔸 T →* H) ≃
      { p : (∀ v, 𝔸.vertexGroup v →* H) × (Γ.E → H) //
        (∀ e ∈ T, p.2 e = 1) ∧ (∀ e, p.2 (Γ.rev e) = (p.2 e)⁻¹) ∧
          ∀ e c, p.2 e * p.1 (Γ.tgt e) (𝔸.ω e c) * (p.2 e)⁻¹ = p.1 (Γ.src e) (𝔸.α e c) } where
  toFun f := ⟨(fun v => f.comp (of T v), fun e => f (edge T e)),
    fun e he => by simp [edge_eq_one he], fun e => by simp,
    fun e c => by
      simp only [MonoidHom.comp_apply, ← map_inv, ← map_mul, edge_mul_of_ω_mul_edge_inv]⟩
  invFun p := lift p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2
  left_inv f := hom_ext (fun v => lift_comp_of ..) (fun e => lift_edge ..)
  right_inv p := by
    ext
    · simp
    · simp

@[simp] theorem homEquiv_apply_coe (f : π₁Tree 𝔸 T →* H) :
    (homEquiv 𝔸 T H f : (∀ v, 𝔸.vertexGroup v →* H) × (Γ.E → H)) =
      (fun v => f.comp (of T v), fun e => f (edge T e)) :=
  (rfl)

@[simp] theorem homEquiv_symm_apply (p) :
    (homEquiv 𝔸 T H).symm p = lift p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2 :=
  (rfl)

end Lift

variable (𝔸 T) in
/-- The group `π₁(𝔸, T)` is generated by the vertex groups and the darts. -/
theorem iSup_range_of_sup_closure_range_edge :
    (⨆ v, (of (𝔸 := 𝔸) T v).range) ⊔ Subgroup.closure (Set.range (edge T)) = ⊤ := by
  have hid : lift (of T) (edge T) (fun _ => edge_eq_one) edge_rev edge_mul_of_ω_mul_edge_inv =
      MonoidHom.id (π₁Tree 𝔸 T) :=
    hom_ext (fun _ => lift_comp_of ..) fun _ => lift_edge ..
  rw [← (MonoidHom.id _).range_eq_top_of_surjective Function.surjective_id, ← hid, range_lift]

/-! ### Comparison with `TauCeti.GraphOfGroups.π₁Tree` -/

omit 𝔸 T in
/-- For a `GraphOfGroups`, the tree presentation of `ofGraphOfGroups 𝔸'` is canonically isomorphic
to `TauCeti.GraphOfGroups.π₁Tree 𝔸' T`, preserving every vertex group and every dart generator. -/
def equivOfGraphOfGroups (𝔸' : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E) :
    𝔸'.π₁Tree T ≃* (ofGraphOfGroups 𝔸').π₁Tree T :=
  MonoidHom.toMulEquiv
    (GraphOfGroups.π₁Tree.lift (of (𝔸 := ofGraphOfGroups 𝔸') T) (edge T)
      (fun _ => edge_eq_one) edge_rev
      fun e c => by
        have h := edge_mul_of_ω_mul_edge_inv (𝔸 := ofGraphOfGroups 𝔸') (T := T) e c
        rw [ofGraphOfGroups_α] at h
        exact h)
    (lift (GraphOfGroups.π₁Tree.of T) (GraphOfGroups.π₁Tree.edge T)
      (fun _ => GraphOfGroups.π₁Tree.edge_eq_one) GraphOfGroups.π₁Tree.edge_rev
      fun e c => by
        have h := GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸') (T := T) e c
        rw [← ofGraphOfGroups_α] at h
        exact h)
    (GraphOfGroups.π₁Tree.hom_ext
      (fun v => MonoidHom.ext fun a => by
        dsimp
        rw [GraphOfGroups.π₁Tree.lift_of]
        exact lift_of (𝔸 := ofGraphOfGroups 𝔸') (T := T) _ _ _ _ _ v a)
      fun e => by
        dsimp
        rw [GraphOfGroups.π₁Tree.lift_edge, lift_edge])
    (hom_ext
      (fun v => MonoidHom.ext fun a => by
        dsimp
        rw [lift_of (𝔸 := ofGraphOfGroups 𝔸') (T := T)]
        exact GraphOfGroups.π₁Tree.lift_of (𝔸 := 𝔸') (T := T) _ _ _ _ _ v a)
      fun e => by
        dsimp
        rw [lift_edge, GraphOfGroups.π₁Tree.lift_edge])

omit 𝔸 T in
@[simp] theorem equivOfGraphOfGroups_of (𝔸' : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E)
    (v : Γ.V) (a : 𝔸'.vertexGroup v) :
    equivOfGraphOfGroups 𝔸' T (GraphOfGroups.π₁Tree.of T v a) = of T v a := by
  simp [equivOfGraphOfGroups]

omit 𝔸 T in
@[simp] theorem equivOfGraphOfGroups_edge (𝔸' : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E)
    (e : Γ.E) :
    equivOfGraphOfGroups 𝔸' T (GraphOfGroups.π₁Tree.edge T e) = edge T e := by
  simp [equivOfGraphOfGroups]

omit 𝔸 T in
@[simp] theorem equivOfGraphOfGroups_symm_of (𝔸' : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E)
    (v : Γ.V) (a : 𝔸'.vertexGroup v) :
    (equivOfGraphOfGroups 𝔸' T).symm (of T v a) = GraphOfGroups.π₁Tree.of T v a := by
  simp [equivOfGraphOfGroups]

omit 𝔸 T in
@[simp] theorem equivOfGraphOfGroups_symm_edge (𝔸' : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E)
    (e : Γ.E) :
    (equivOfGraphOfGroups 𝔸' T).symm (edge T e) = GraphOfGroups.π₁Tree.edge T e := by
  simp [equivOfGraphOfGroups]

/-! ### Functoriality for strict morphisms and isomorphisms -/

section Map

variable {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} {ℂ : PreGraphOfGroups.{u, v, w₃, x₃} Γ}

/-- A morphism `F : 𝔸 → 𝔹` over the identity of `Γ` induces `π₁(𝔸, T) →* π₁(𝔹, T)` sending
`of T v a` to `of T v (F.vertexHom v a)` and `edge T e` to `edge T e`. -/
def map (F : Hom 𝔸 𝔹) : 𝔸.π₁Tree T →* 𝔹.π₁Tree T :=
  lift (fun v => (of T v).comp (F.vertexHom v)) (edge T) (fun _ => edge_eq_one) edge_rev
    fun e c => by
      simp only [MonoidHom.comp_apply, F.vertexHom_ω, F.vertexHom_α]
      exact edge_mul_of_ω_mul_edge_inv e (F.edgeHom (Γ.toGeomEdge e) c)

@[simp] theorem map_of (F : Hom 𝔸 𝔹) (v : Γ.V) (a : 𝔸.vertexGroup v) :
    map F (of T v a) = of T v (F.vertexHom v a) :=
  lift_of ..

@[simp] theorem map_comp_of (F : Hom 𝔸 𝔹) (v : Γ.V) :
    (map F (T := T)).comp (of T v) = (of T v).comp (F.vertexHom v) :=
  lift_comp_of ..

@[simp] theorem map_edge (F : Hom 𝔸 𝔹) (e : Γ.E) : map (T := T) F (edge T e) = edge T e :=
  lift_edge ..

@[simp] theorem map_id : map (T := T) (Hom.id 𝔸) = MonoidHom.id (𝔸.π₁Tree T) :=
  hom_ext (fun v => by ext a; simp) fun e => by simp

@[simp] theorem map_comp_map (G : Hom 𝔹 ℂ) (F : Hom 𝔸 𝔹) :
    (map (T := T) G).comp (map (T := T) F) = map (T := T) (G.comp F) :=
  hom_ext (fun v => by ext a; simp) fun e => by simp

@[simp] theorem map_map (G : Hom 𝔹 ℂ) (F : Hom 𝔸 𝔹) (z : 𝔸.π₁Tree T) :
    map G (map F z) = map (G.comp F) z :=
  DFunLike.congr_fun (map_comp_map G F) z

/-- An isomorphism of pre-graphs of groups over the identity of `Γ` induces an isomorphism
`π₁(𝔸, T) ≃* π₁(𝔹, T)`. -/
def mapEquiv (F : Iso 𝔸 𝔹) : 𝔸.π₁Tree T ≃* 𝔹.π₁Tree T :=
  MonoidHom.toMulEquiv (map F.toHom) (map F.symm.toHom)
    (by rw [map_comp_map, F.symm_comp_toHom, map_id])
    (by rw [map_comp_map, F.toHom_comp_symm, map_id])

@[simp] theorem mapEquiv_of (F : Iso 𝔸 𝔹) (v : Γ.V) (a : 𝔸.vertexGroup v) :
    mapEquiv (T := T) F (of T v a) = of T v (F.vertexEquiv v a) := by
  simp [mapEquiv]

@[simp] theorem mapEquiv_edge (F : Iso 𝔸 𝔹) (e : Γ.E) :
    mapEquiv (T := T) F (edge T e) = edge T e :=
  map_edge F.toHom e

@[simp] theorem mapEquiv_symm (F : Iso 𝔸 𝔹) :
    (mapEquiv (T := T) F).symm = mapEquiv (T := T) F.symm := by
  ext z
  rfl

@[simp] theorem mapEquiv_refl :
    mapEquiv (T := T) (Iso.refl 𝔸) = MulEquiv.refl (𝔸.π₁Tree T) := by
  ext z
  simp [mapEquiv]

@[simp] theorem mapEquiv_trans (F : Iso 𝔸 𝔹) (G : Iso 𝔹 ℂ) :
    (mapEquiv (T := T) F).trans (mapEquiv (T := T) G) = mapEquiv (T := T) (F.trans G) := by
  ext z
  simp [mapEquiv]

end Map

/-! ### Functoriality for twisted morphisms and twisted isomorphisms -/

section TwistedMap

variable {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} {ℂ : PreGraphOfGroups.{u, v, w₃, x₃} Γ}

/-- The local edge element `of (src e) γ_{rev e} * edge e * (of (tgt e) γ_e)⁻¹` of a twisted
morphism `F : 𝔸 → 𝔹`. -/
def twistedEdge (F : TwistedHom 𝔸 𝔹) (T : Set Γ.E) (e : Γ.E) : 𝔹.π₁Tree T :=
  of T (Γ.tgt (Γ.rev e)) (F.twist (Γ.rev e)) * edge T e * (of T (Γ.tgt e) (F.twist e))⁻¹

theorem twistedEdge_def (F : TwistedHom 𝔸 𝔹) (T : Set Γ.E) (e : Γ.E) :
    twistedEdge F T e =
      of T (Γ.tgt (Γ.rev e)) (F.twist (Γ.rev e)) * edge T e * (of T (Γ.tgt e) (F.twist e))⁻¹ :=
  (rfl)

@[simp] theorem twistedEdge_rev (F : TwistedHom 𝔸 𝔹) (T : Set Γ.E) (e : Γ.E) :
    twistedEdge F T (Γ.rev e) = (twistedEdge F T e)⁻¹ := by
  simp only [twistedEdge_def, edge_rev, mul_inv_rev, inv_inv, mul_assoc]
  rw [congrArg (fun d => of T (Γ.tgt d) (F.twist d)) (Γ.rev_rev e)]

theorem twistedEdge_mul_of_ω_mul_twistedEdge_inv (F : TwistedHom 𝔸 𝔹) (T : Set Γ.E) (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    twistedEdge F T e * of T (Γ.tgt e) (F.vertexHom (Γ.tgt e) (𝔸.ω e c)) *
        (twistedEdge F T e)⁻¹ =
      of T (Γ.src e) (F.vertexHom (Γ.src e) (𝔸.α e c)) := by
  simp only [twistedEdge_def, F.vertexHom_ω, F.vertexHom_α, map_mul, map_inv, of_cast]
  rw [← edge_mul_of_ω_mul_edge_inv]
  group

@[simp] theorem twistedEdge_toTwistedHom (F : Hom 𝔸 𝔹) (T : Set Γ.E) (e : Γ.E) :
    twistedEdge F.toTwistedHom T e = edge T e := by
  simp [twistedEdge_def]

/-- The vertex conjugator `k_v ∈ π₁(𝔹, T.darts)` obtained by multiplying `twistedEdge` along the
tree path `T.path v₀ v`. -/
noncomputable def treeTwist (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ v : Γ.V) :
    𝔹.π₁Tree T.darts :=
  (T.path v₀ v).weight fun {a b : Γ.V} (e : a ⟶ b) => twistedEdge F T.darts e.val

@[simp] theorem treeTwist_self (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V) :
    treeTwist F T v₀ v₀ = 1 := by
  simp [treeTwist]

theorem treeTwist_tgt (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts) :
    treeTwist F T v₀ (Γ.tgt e) = treeTwist F T v₀ (Γ.src e) * twistedEdge F T.darts e :=
  T.weight_path_tgt v₀ he (twistedEdge_rev F T.darts e)

@[simp] theorem treeTwist_toTwistedHom (F : Hom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ v : Γ.V) :
    treeTwist F.toTwistedHom T v₀ v = 1 :=
  T.weight_path_eq_one (fun e he => by simp [he]) v₀ v

/-- The homomorphism `π₁(𝔸, T.darts) →* π₁(𝔹, T.darts)` induced by a twisted morphism
`F : 𝔸 → 𝔹` at a spanning tree `T` and base vertex `v₀`: it sends `of v a` to
`k_v * of v (φ_v a) * k_v⁻¹` and `edge e` to `k_{src e} * twistedEdge F e * k_{tgt e}⁻¹`, which
kills every dart of `T`. -/
noncomputable def twistedMap (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V) :
    𝔸.π₁Tree T.darts →* 𝔹.π₁Tree T.darts :=
  conjLift (treeTwist F T v₀) (fun v => (of T.darts v).comp (F.vertexHom v))
    (twistedEdge F T.darts)
    (fun e he => by
      rw [← treeTwist_tgt F T v₀ he, mul_inv_cancel])
    (twistedEdge_rev F T.darts)
    (twistedEdge_mul_of_ω_mul_twistedEdge_inv F T.darts)

@[simp] theorem twistedMap_of (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    twistedMap F T v₀ (of T.darts v a) =
      treeTwist F T v₀ v * of T.darts v (F.vertexHom v a) * (treeTwist F T v₀ v)⁻¹ :=
  conjLift_of ..

@[simp] theorem twistedMap_comp_of (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ v : Γ.V) :
    (twistedMap F T v₀).comp (of T.darts v) =
      (MulAut.conj (treeTwist F T v₀ v) : 𝔹.π₁Tree T.darts →* 𝔹.π₁Tree T.darts).comp
        ((of T.darts v).comp (F.vertexHom v)) :=
  conjLift_comp_of ..

@[simp] theorem twistedMap_edge (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V)
    (e : Γ.E) :
    twistedMap F T v₀ (edge T.darts e) =
      treeTwist F T v₀ (Γ.src e) * twistedEdge F T.darts e * (treeTwist F T v₀ (Γ.tgt e))⁻¹ :=
  conjLift_edge ..

@[simp] theorem twistedMap_toTwistedHom (F : Hom 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V) :
    twistedMap F.toTwistedHom T v₀ = map F :=
  hom_ext (fun v => by ext a; simp) fun e => by simp

@[simp] theorem twistedMap_id (T : Γ.SpanningTree) (v₀ : Γ.V) :
    twistedMap (TwistedHom.id 𝔸) T v₀ = MonoidHom.id (𝔸.π₁Tree T.darts) := by
  rw [← Hom.toTwistedHom_id, twistedMap_toTwistedHom, map_id]

private theorem twistedMap_twistedEdge (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹)
    (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E) :
    twistedMap G T v₀ (twistedEdge F T.darts e) =
      treeTwist G T v₀ (Γ.src e) * twistedEdge (G.comp F) T.darts e *
        (treeTwist G T v₀ (Γ.tgt e))⁻¹ := by
  simp only [twistedEdge_def, map_mul, map_inv, twistedMap_of, twistedMap_edge]
  rw [congrArg (treeTwist G T v₀) (Γ.tgt_rev e)]
  simp only [TwistedHom.comp_twist, map_mul]
  group

private theorem twistedMap_weight_path (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹)
    (T : Γ.SpanningTree) (v₀ : Γ.V) {u v : Γ.V} (p : Γ.Path u v) :
    twistedMap G T v₀ (p.weight fun {a b : Γ.V} (e : a ⟶ b) => twistedEdge F T.darts e.val) =
      treeTwist G T v₀ u *
          (p.weight fun {a b : Γ.V} (e : a ⟶ b) => twistedEdge (G.comp F) T.darts e.val) *
        (treeTwist G T v₀ v)⁻¹ := by
  induction p with
  | nil => simp
  | @cons b c q f ih =>
    simp only [Quiver.Path.weight_cons, map_mul, ih, twistedMap_twistedEdge]
    rw [f.property.1, f.property.2]
    group

/-- Applying `twistedMap G` to the vertex conjugator `treeTwist F` and multiplying by `treeTwist G`
gives the vertex conjugator `treeTwist (G.comp F)` of the composite. -/
theorem twistedMap_treeTwist (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹) (T : Γ.SpanningTree)
    (v₀ v : Γ.V) :
    twistedMap G T v₀ (treeTwist F T v₀ v) * treeTwist G T v₀ v = treeTwist (G.comp F) T v₀ v := by
  unfold treeTwist
  rw [twistedMap_weight_path G F T v₀ (T.path v₀ v)]
  simp [treeTwist]

@[simp] theorem twistedMap_comp_twistedMap (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹)
    (T : Γ.SpanningTree) (v₀ : Γ.V) :
    (twistedMap G T v₀).comp (twistedMap F T v₀) = twistedMap (G.comp F) T v₀ := by
  refine hom_ext (fun v => MonoidHom.ext fun a => ?_) fun e => ?_
  · have h := twistedMap_treeTwist G F T v₀ v
    simp only [MonoidHom.comp_apply, twistedMap_of, map_mul, map_inv, TwistedHom.comp_vertexHom]
    rw [← h]
    group
  · have hsrc := twistedMap_treeTwist G F T v₀ (Γ.src e)
    have htgt := twistedMap_treeTwist G F T v₀ (Γ.tgt e)
    simp only [MonoidHom.comp_apply, twistedMap_edge, map_mul, map_inv, twistedMap_twistedEdge]
    rw [← hsrc, ← htgt]
    group

@[simp] theorem twistedMap_twistedMap (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹)
    (T : Γ.SpanningTree) (v₀ : Γ.V) (z : 𝔸.π₁Tree T.darts) :
    twistedMap G T v₀ (twistedMap F T v₀ z) = twistedMap (G.comp F) T v₀ z :=
  DFunLike.congr_fun (twistedMap_comp_twistedMap G F T v₀) z

/-- A twisted isomorphism of pre-graphs of groups over the identity of `Γ` induces an isomorphism
`π₁(𝔸, T.darts) ≃* π₁(𝔹, T.darts)` for any spanning tree `T` and base vertex `v₀`. -/
noncomputable def twistedMapEquiv (F : TwistedIso 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V) :
    𝔸.π₁Tree T.darts ≃* 𝔹.π₁Tree T.darts :=
  MonoidHom.toMulEquiv (twistedMap F.toTwistedHom T v₀) (twistedMap F.symm.toTwistedHom T v₀)
    (by rw [twistedMap_comp_twistedMap, F.symm_comp_toTwistedHom, twistedMap_id])
    (by rw [twistedMap_comp_twistedMap, F.toTwistedHom_comp_symm, twistedMap_id])

@[simp] theorem twistedMapEquiv_of (F : TwistedIso 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    twistedMapEquiv F T v₀ (of T.darts v a) =
      treeTwist F.toTwistedHom T v₀ v * of T.darts v (F.vertexEquiv v a) *
        (treeTwist F.toTwistedHom T v₀ v)⁻¹ := by
  simp [twistedMapEquiv]

@[simp] theorem twistedMapEquiv_edge (F : TwistedIso 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V)
    (e : Γ.E) :
    twistedMapEquiv F T v₀ (edge T.darts e) =
      treeTwist F.toTwistedHom T v₀ (Γ.src e) * twistedEdge F.toTwistedHom T.darts e *
        (treeTwist F.toTwistedHom T v₀ (Γ.tgt e))⁻¹ :=
  twistedMap_edge F.toTwistedHom T v₀ e

@[simp] theorem twistedMapEquiv_symm (F : TwistedIso 𝔸 𝔹) (T : Γ.SpanningTree) (v₀ : Γ.V) :
    (twistedMapEquiv F T v₀).symm = twistedMapEquiv F.symm T v₀ := by
  ext z
  rfl

@[simp] theorem twistedMapEquiv_refl (T : Γ.SpanningTree) (v₀ : Γ.V) :
    twistedMapEquiv (TwistedIso.refl 𝔸) T v₀ = MulEquiv.refl (𝔸.π₁Tree T.darts) := by
  ext z
  simp [twistedMapEquiv]

@[simp] theorem twistedMapEquiv_trans (F : TwistedIso 𝔸 𝔹) (G : TwistedIso 𝔹 ℂ)
    (T : Γ.SpanningTree) (v₀ : Γ.V) :
    (twistedMapEquiv F T v₀).trans (twistedMapEquiv G T v₀) =
      twistedMapEquiv (F.trans G) T v₀ := by
  ext z
  simp [twistedMapEquiv]

end TwistedMap

/-! ### Degenerate cases -/

section Degenerate

variable (𝔸 T)

/-- Over a graph with a single vertex and no edges, `π₁(𝔸, T)` is the vertex group. -/
def vertexEquivOfIsEmpty [Unique Γ.V] [IsEmpty Γ.E] : 𝔸.vertexGroup default ≃* π₁Tree 𝔸 T :=
  (GraphOfGroups.π₁Tree.vertexEquivOfIsEmpty (𝔸.toGraphOfGroups isEmptyElim) T).trans
    (equivOfGraphOfGroups (𝔸.toGraphOfGroups isEmptyElim) T)

@[simp] theorem vertexEquivOfIsEmpty_apply [Unique Γ.V] [IsEmpty Γ.E]
    (a : 𝔸.vertexGroup default) :
    vertexEquivOfIsEmpty 𝔸 T a = of T default a := by
  simp only [vertexEquivOfIsEmpty, MulEquiv.trans_apply]
  rw [GraphOfGroups.π₁Tree.vertexEquivOfIsEmpty_apply]
  exact equivOfGraphOfGroups_of (𝔸.toGraphOfGroups isEmptyElim) T default a

@[simp] theorem vertexEquivOfIsEmpty_symm_of [Unique Γ.V] [IsEmpty Γ.E]
    (a : 𝔸.vertexGroup default) :
    (vertexEquivOfIsEmpty 𝔸 T).symm (of T default a) = a :=
  (MulEquiv.symm_apply_eq _).2 (vertexEquivOfIsEmpty_apply 𝔸 T a).symm

/-- With trivial edge groups and a reversal-closed set `T` of darts, `π₁(𝔸, T)` is the free
product of the vertex groups and of the free group on the darts of an orientation `O` outside
`T`. -/
noncomputable def equivCoprodFreeGroup [∀ y, Subsingleton (𝔸.edgeGroup y)] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    π₁Tree 𝔸 T ≃* Monoid.Coprod (Monoid.CoprodI 𝔸.vertexGroup) (FreeGroup ↥(O \ T)) :=
  (equivOfGraphOfGroups
      (𝔸.toGraphOfGroups fun _ => Function.injective_of_subsingleton _) T).symm.trans
    (GraphOfGroups.π₁Tree.equivCoprodFreeGroup _ hO hT)

@[simp] theorem equivCoprodFreeGroup_of [∀ y, Subsingleton (𝔸.edgeGroup y)] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (v : Γ.V) (a : 𝔸.vertexGroup v) :
    equivCoprodFreeGroup 𝔸 T hO hT (of T v a) = Monoid.Coprod.inl (Monoid.CoprodI.of a) := by
  simp only [equivCoprodFreeGroup, MulEquiv.trans_apply]
  rw [equivOfGraphOfGroups_symm_of (𝔸.toGraphOfGroups _)]
  exact GraphOfGroups.π₁Tree.equivCoprodFreeGroup_of (𝔸 := 𝔸.toGraphOfGroups _) hO hT v a

theorem equivCoprodFreeGroup_edge_eq_dartWord [∀ y, Subsingleton (𝔸.edgeGroup y)]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (e : Γ.E) :
    equivCoprodFreeGroup 𝔸 T hO hT (edge T e) =
      Monoid.Coprod.inr (GraphOfGroups.π₁Tree.dartWord O T e) := by
  simp only [equivCoprodFreeGroup, MulEquiv.trans_apply]
  rw [equivOfGraphOfGroups_symm_edge (𝔸.toGraphOfGroups _)]
  exact GraphOfGroups.π₁Tree.equivCoprodFreeGroup_edge_eq_dartWord hO hT e

@[simp] theorem equivCoprodFreeGroup_edge [∀ y, Subsingleton (𝔸.edgeGroup y)] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E} (he : e ∈ O \ T) :
    equivCoprodFreeGroup 𝔸 T hO hT (edge T e) = Monoid.Coprod.inr (FreeGroup.of ⟨e, he⟩) := by
  rw [equivCoprodFreeGroup_edge_eq_dartWord 𝔸 T hO hT e, GraphOfGroups.π₁Tree.dartWord_of_mem he]

@[simp] theorem equivCoprodFreeGroup_symm_inl [∀ y, Subsingleton (𝔸.edgeGroup y)]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    (equivCoprodFreeGroup 𝔸 T hO hT).symm (Monoid.Coprod.inl (Monoid.CoprodI.of a)) =
      of T v a := by
  rw [MulEquiv.symm_apply_eq]
  exact (equivCoprodFreeGroup_of 𝔸 T hO hT v a).symm

@[simp] theorem equivCoprodFreeGroup_symm_of [∀ y, Subsingleton (𝔸.edgeGroup y)]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (e : ↥(O \ T)) :
    (equivCoprodFreeGroup 𝔸 T hO hT).symm (Monoid.Coprod.inr (FreeGroup.of e)) = edge T e.val := by
  rw [MulEquiv.symm_apply_eq]
  exact (equivCoprodFreeGroup_edge 𝔸 T hO hT e.property).symm

/-- When all vertex groups of `𝔸` are trivial, `π₁(𝔸, T)` is isomorphic to the fundamental group
of the trivial graph of groups `GraphOfGroups.trivial Γ`. -/
private def equivTrivial [∀ v, Subsingleton (𝔸.vertexGroup v)] :
    π₁Tree 𝔸 T ≃* (GraphOfGroups.trivial Γ).π₁Tree T :=
  MonoidHom.toMulEquiv
    (lift (fun _ => 1) (GraphOfGroups.π₁Tree.edge (𝔸 := GraphOfGroups.trivial Γ) T)
      (fun _ => GraphOfGroups.π₁Tree.edge_eq_one) GraphOfGroups.π₁Tree.edge_rev
      fun e c => by
        simp [Subsingleton.elim (𝔸.ω e c) 1, Subsingleton.elim (𝔸.α e c) 1])
    (GraphOfGroups.π₁Tree.lift (𝔸 := GraphOfGroups.trivial Γ) (fun _ => 1) (edge T)
      (fun _ => edge_eq_one) edge_rev fun _ _ => by simp)
    (hom_ext (fun _ => MonoidHom.ext fun a => by simp [Subsingleton.elim a 1]) fun e => by simp)
    (GraphOfGroups.π₁Tree.hom_ext
      (fun _ => MonoidHom.ext fun a => by simp [Subsingleton.elim a 1]) fun e => by simp)

@[simp] private theorem equivTrivial_edge [∀ v, Subsingleton (𝔸.vertexGroup v)] (e : Γ.E) :
    equivTrivial 𝔸 T (edge T e) =
      GraphOfGroups.π₁Tree.edge (𝔸 := GraphOfGroups.trivial Γ) T e := by
  simp [equivTrivial]

/-- A pre-graph of groups with trivial vertex groups, relative to a reversal-closed set `T` of
darts, has fundamental group free on the darts of `O \ T` for any orientation `O`. -/
noncomputable def equivFreeGroup [∀ v, Subsingleton (𝔸.vertexGroup v)] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    π₁Tree 𝔸 T ≃* FreeGroup ↥(O \ T) :=
  (equivTrivial 𝔸 T).trans
    (GraphOfGroups.π₁Tree.equivFreeGroup (GraphOfGroups.trivial Γ) hO hT)

theorem equivFreeGroup_edge_eq_dartWord [∀ v, Subsingleton (𝔸.vertexGroup v)] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (e : Γ.E) :
    equivFreeGroup 𝔸 T hO hT (edge T e) = GraphOfGroups.π₁Tree.dartWord O T e := by
  rw [equivFreeGroup, MulEquiv.trans_apply, equivTrivial_edge,
    GraphOfGroups.π₁Tree.equivFreeGroup_edge_eq_dartWord]

@[simp] theorem equivFreeGroup_edge [∀ v, Subsingleton (𝔸.vertexGroup v)] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E} (he : e ∈ O \ T) :
    equivFreeGroup 𝔸 T hO hT (edge T e) = FreeGroup.of ⟨e, he⟩ := by
  rw [equivFreeGroup_edge_eq_dartWord, GraphOfGroups.π₁Tree.dartWord_of_mem he]

@[simp] theorem equivFreeGroup_symm_of [∀ v, Subsingleton (𝔸.vertexGroup v)] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (x : ↥(O \ T)) :
    (equivFreeGroup 𝔸 T hO hT).symm (FreeGroup.of x) = edge T x.val := by
  rw [MulEquiv.symm_apply_eq]
  exact (equivFreeGroup_edge 𝔸 T hO hT x.property).symm

/-- When every geometric edge meets `T` (in particular, when `Γ` is a tree and `T` is the set of
all darts), `π₁(𝔸, T)` is generated by the images of the vertex groups. -/
theorem iSup_range_of_eq_top (hT : ∀ e, e ∈ T ∨ Γ.rev e ∈ T) :
    (⨆ v, (of (𝔸 := 𝔸) T v).range) = ⊤ := by
  have hedge : ∀ e : Γ.E, (edge (𝔸 := 𝔸) T e) = 1 := fun e =>
    (hT e).elim edge_eq_one edge_eq_one_of_rev_mem
  have hcl : Subgroup.closure (Set.range (edge (𝔸 := 𝔸) T)) = ⊥ :=
    Subgroup.closure_eq_bot_iff.mpr (Set.forall_mem_range.mpr hedge)
  simpa [hcl] using iSup_range_of_sup_closure_range_edge 𝔸 T

end Degenerate

end π₁Tree

/-! ### Presentations -/

/-- Presentation data for a pre-graph of groups: presentations of the vertex groups, a
generating set of every edge group, and words for the images of the generators under the
boundary homomorphisms. -/
structure Presentation where
  /-- The generator type `S_v` of the chosen presentation of `A_v`. -/
  generator : Γ.V → Type y
  /-- The relator set `R_v` of the chosen presentation of `A_v`. -/
  relator : ∀ v, Set (FreeGroup (generator v))
  /-- The presentation isomorphism `A_v ≃* PresentedGroup (R_v)`. -/
  presentation : ∀ v, 𝔸.vertexGroup v ≃* PresentedGroup (relator v)
  /-- The chosen generating set `C_e` of each edge group. -/
  edgeGenerator : ∀ g : Γ.GeomEdge, Set (𝔸.edgeGroup g)
  /-- The chosen edge generators generate the edge group. -/
  closure_edgeGenerator_eq_top : ∀ g : Γ.GeomEdge,
    Subgroup.closure (edgeGenerator g) = ⊤
  /-- Words in the terminal vertex generators representing `ω_e` on the edge generators. -/
  wordω : ∀ e : Γ.E, edgeGenerator (Γ.toGeomEdge e) → FreeGroup (generator (Γ.tgt e))
  /-- Words in the source vertex generators representing `α_e` on the edge generators. -/
  wordα : ∀ e : Γ.E, edgeGenerator (Γ.toGeomEdge e) → FreeGroup (generator (Γ.src e))
  /-- The words `wordω e` represent `ω_e` under the chosen presentations. -/
  presentation_ω : ∀ e (c : edgeGenerator (Γ.toGeomEdge e)),
    presentation (Γ.tgt e) (𝔸.ω e c.val) = PresentedGroup.mk (relator (Γ.tgt e)) (wordω e c)
  /-- The words `wordα e` represent `α_e` under the chosen presentations. -/
  presentation_α : ∀ e (c : edgeGenerator (Γ.toGeomEdge e)),
    presentation (Γ.src e) (𝔸.α e c.val) = PresentedGroup.mk (relator (Γ.src e)) (wordα e c)

namespace Presentation

variable {𝔸}

/-- The generator type `(Σ v, S_v) ⊕ Γ.E` of the presentation of `π₁(𝔸, T)`. -/
abbrev Gen (P : 𝔸.Presentation) := (Σ v, P.generator v) ⊕ Γ.E

/-- The relators of `π₁(𝔸, T)` read off from the presentation data: the relators of every
vertex presentation, `rev e * e`, `e · wordω e c · e⁻¹ · (wordα e c)⁻¹`, and `e` for
`e ∈ T`. -/
def rels (P : 𝔸.Presentation) (T : Set Γ.E) : Set (FreeGroup P.Gen) :=
  (⋃ v, FreeGroup.map (fun s => (Sum.inl ⟨v, s⟩ : P.Gen)) '' P.relator v) ∪
    Set.range (fun e : Γ.E =>
      FreeGroup.of (Sum.inr (Γ.rev e) : P.Gen) * FreeGroup.of (Sum.inr e)) ∪
    Set.range (fun p : Σ e : Γ.E, P.edgeGenerator (Γ.toGeomEdge e) =>
      FreeGroup.of (Sum.inr p.1 : P.Gen) *
        FreeGroup.map (fun s => (Sum.inl ⟨Γ.tgt p.1, s⟩ : P.Gen)) (P.wordω p.1 p.2) *
        (FreeGroup.of (Sum.inr p.1 : P.Gen))⁻¹ *
        (FreeGroup.map (fun s => (Sum.inl ⟨Γ.src p.1, s⟩ : P.Gen))
          (P.wordα p.1 p.2))⁻¹) ∪
    (fun e => FreeGroup.of (Sum.inr e : P.Gen)) '' T

/-- The elements of the relator set of `π₁(𝔸, T)` are exactly the relators of a vertex
presentation, the reversal relators, the edge relators at the edge generators, and the
trivializing relators for darts in `T`. -/
theorem mem_rels_iff (P : 𝔸.Presentation) (T : Set Γ.E) {r : FreeGroup P.Gen} :
    r ∈ P.rels T ↔
      (∃ (v : Γ.V) (w : FreeGroup (P.generator v)),
        w ∈ P.relator v ∧ r = FreeGroup.map (fun s => (Sum.inl ⟨v, s⟩ : P.Gen)) w) ∨
      (∃ e : Γ.E, r = FreeGroup.of (Sum.inr (Γ.rev e) : P.Gen) * FreeGroup.of (Sum.inr e)) ∨
      (∃ (e : Γ.E) (c : P.edgeGenerator (Γ.toGeomEdge e)),
        r = FreeGroup.of (Sum.inr e : P.Gen) *
          FreeGroup.map (fun s => (Sum.inl ⟨Γ.tgt e, s⟩ : P.Gen)) (P.wordω e c) *
          (FreeGroup.of (Sum.inr e : P.Gen))⁻¹ *
          (FreeGroup.map (fun s => (Sum.inl ⟨Γ.src e, s⟩ : P.Gen)) (P.wordα e c))⁻¹) ∨
      (∃ e : Γ.E, e ∈ T ∧ r = FreeGroup.of (Sum.inr e : P.Gen)) := by
  unfold rels
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_range]
  constructor
  · rintro (((⟨v, w, hw, rfl⟩ | ⟨e, rfl⟩) | ⟨⟨e, c⟩, rfl⟩) | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨v, w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨e, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, c, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))
  · rintro (⟨v, w, hw, rfl⟩ | ⟨e, rfl⟩ | ⟨e, c, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨v, w, hw, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨e, rfl⟩))
    · exact Or.inl (Or.inr ⟨⟨e, c⟩, rfl⟩)
    · exact Or.inr ⟨e, he, rfl⟩

/-- The image of a vertex relator in the relator set of `π₁(𝔸, T)`. -/
theorem mem_rels_vertex (P : 𝔸.Presentation) (T : Set Γ.E) {v : Γ.V}
    {r : FreeGroup (P.generator v)} (hr : r ∈ P.relator v) :
    FreeGroup.map (fun s => (Sum.inl ⟨v, s⟩ : P.Gen)) r ∈ P.rels T :=
  (P.mem_rels_iff T).mpr (Or.inl ⟨v, r, hr, rfl⟩)

/-- The reversal relator `rev e * e` of a dart. -/
theorem mem_rels_rev (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E) :
    FreeGroup.of (Sum.inr (Γ.rev e) : P.Gen) * FreeGroup.of (Sum.inr e) ∈ P.rels T :=
  (P.mem_rels_iff T).mpr (Or.inr (Or.inl ⟨e, rfl⟩))

/-- The edge relator `e · wordω e c · e⁻¹ · (wordα e c)⁻¹` of a dart and an edge
generator. -/
theorem mem_rels_edge (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E)
    (c : P.edgeGenerator (Γ.toGeomEdge e)) :
    FreeGroup.of (Sum.inr e : P.Gen) *
        FreeGroup.map (fun s => (Sum.inl ⟨Γ.tgt e, s⟩ : P.Gen)) (P.wordω e c) *
        (FreeGroup.of (Sum.inr e : P.Gen))⁻¹ *
        (FreeGroup.map (fun s => (Sum.inl ⟨Γ.src e, s⟩ : P.Gen)) (P.wordα e c))⁻¹ ∈
      P.rels T :=
  (P.mem_rels_iff T).mpr (Or.inr (Or.inr (Or.inl ⟨e, c, rfl⟩)))

/-- The trivializing relator `e` of a dart in `T`. -/
theorem mem_rels_tree (P : 𝔸.Presentation) (T : Set Γ.E) {e : Γ.E} (he : e ∈ T) :
    FreeGroup.of (Sum.inr e : P.Gen) ∈ P.rels T :=
  (P.mem_rels_iff T).mpr (Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩)))

/-- The inclusion of the vertex generators sends the relators of `A_v` into the relators of
`π₁(𝔸, T)`. -/
private theorem relator_mapsTo (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V) :
    Set.MapsTo (FreeGroup.map fun s => (Sum.inl ⟨v, s⟩ : P.Gen))
      (P.relator v) (P.rels T) :=
  fun _ hr => P.mem_rels_vertex T hr

/-- The homomorphism `PresentedGroup (R_v) →* PresentedGroup (P.rels T)` induced by the
inclusion of the vertex generators. -/
noncomputable def vertexPresentationHom (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V) :
    PresentedGroup (P.relator v) →* PresentedGroup (P.rels T) :=
  PresentedGroup.map (FreeGroup.map fun s => (Sum.inl ⟨v, s⟩ : P.Gen)) (P.relator_mapsTo T v)

/-- `vertexPresentationHom` sends a generator to the corresponding vertex generator. -/
@[simp] theorem vertexPresentationHom_of (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (s : P.generator v) :
    P.vertexPresentationHom T v (PresentedGroup.of s) =
      PresentedGroup.of (Sum.inl ⟨v, s⟩) := by
  rw [vertexPresentationHom, PresentedGroup.map_of, FreeGroup.map.of]
  exact (PresentedGroup.of_eq_mk_of (rels := P.rels T) (Sum.inl ⟨v, s⟩)).symm

/-- `vertexPresentationHom` sends the class of a word to its image under the generator
inclusion. -/
@[simp] theorem vertexPresentationHom_mk (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (w : FreeGroup (P.generator v)) :
    P.vertexPresentationHom T v (PresentedGroup.mk (P.relator v) w) =
      PresentedGroup.mk (P.rels T)
        (FreeGroup.map (fun s => (Sum.inl ⟨v, s⟩ : P.Gen)) w) :=
  PresentedGroup.map_mk (FreeGroup.map fun s => (Sum.inl ⟨v, s⟩ : P.Gen))
    (P.relator_mapsTo T v) w

/-- The homomorphism `A_v →* PresentedGroup (P.rels T)` induced by the presentation of `A_v`. -/
noncomputable def vertexHom (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V) :
    𝔸.vertexGroup v →* PresentedGroup (P.rels T) :=
  (P.vertexPresentationHom T v).comp (P.presentation v).toMonoidHom

/-- The defining value of `vertexHom`. -/
theorem vertexHom_apply (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    P.vertexHom T v a = P.vertexPresentationHom T v (P.presentation v a) := by
  simp only [vertexHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- `vertexHom` sends the element of `A_v` representing a generator `s ∈ S_v` to the
corresponding vertex generator. -/
@[simp] theorem vertexHom_presentation_symm_of (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (s : P.generator v) :
    P.vertexHom T v ((P.presentation v).symm (PresentedGroup.of s)) =
      PresentedGroup.of (Sum.inl ⟨v, s⟩) := by
  rw [vertexHom_apply, MulEquiv.apply_symm_apply, vertexPresentationHom_of]

/-- The value of `vertexHom` on the image of `ω_e` at an edge generator. -/
theorem vertexHom_ω (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E)
    (c : P.edgeGenerator (Γ.toGeomEdge e)) :
    P.vertexHom T (Γ.tgt e) (𝔸.ω e c.val) =
      PresentedGroup.mk (P.rels T)
        (FreeGroup.map (fun s => (Sum.inl ⟨Γ.tgt e, s⟩ : P.Gen)) (P.wordω e c)) := by
  rw [vertexHom_apply, P.presentation_ω e c, P.vertexPresentationHom_mk]

/-- The value of `vertexHom` on the image of `α_e` at an edge generator. -/
theorem vertexHom_α (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E)
    (c : P.edgeGenerator (Γ.toGeomEdge e)) :
    P.vertexHom T (Γ.src e) (𝔸.α e c.val) =
      PresentedGroup.mk (P.rels T)
        (FreeGroup.map (fun s => (Sum.inl ⟨Γ.src e, s⟩ : P.Gen)) (P.wordα e c)) := by
  rw [vertexHom_apply, P.presentation_α e c, P.vertexPresentationHom_mk]

/-- In `PresentedGroup (P.rels T)`, the dart `e` conjugates the image of `ω_e c` to the image
of `α_e c` for every element `c` of the edge group. -/
theorem of_mul_vertexHom_ω_mul_of_inv (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen) *
        P.vertexHom T (Γ.tgt e) (𝔸.ω e c) *
        (PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen))⁻¹ =
      P.vertexHom T (Γ.src e) (𝔸.α e c) := by
  let L : 𝔸.edgeGroup (Γ.toGeomEdge e) →* PresentedGroup (P.rels T) :=
    (MulAut.conj (PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen))).toMonoidHom.comp
      ((P.vertexHom T (Γ.tgt e)).comp (𝔸.ω e))
  let R : 𝔸.edgeGroup (Γ.toGeomEdge e) →* PresentedGroup (P.rels T) :=
    (P.vertexHom T (Γ.src e)).comp (𝔸.α e)
  have hL : ∀ x, L x = PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen) *
      P.vertexHom T (Γ.tgt e) (𝔸.ω e x) *
      (PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen))⁻¹ := by
    intro x
    simp [L, MulAut.conj_apply]
  have hR : ∀ x, R x = P.vertexHom T (Γ.src e) (𝔸.α e x) := by
    intro x
    simp [R]
  have hgen : Set.EqOn L R (P.edgeGenerator (Γ.toGeomEdge e)) := by
    intro x hx
    let cc : P.edgeGenerator (Γ.toGeomEdge e) := ⟨x, hx⟩
    have hrel := PresentedGroup.one_of_mem (P.mem_rels_edge T e cc)
    have hrel' : PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen) *
        PresentedGroup.mk (P.rels T)
          (FreeGroup.map (fun s => (Sum.inl ⟨Γ.tgt e, s⟩ : P.Gen)) (P.wordω e cc)) *
        (PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen))⁻¹ *
        (PresentedGroup.mk (P.rels T)
          (FreeGroup.map (fun s => (Sum.inl ⟨Γ.src e, s⟩ : P.Gen))
            (P.wordα e cc)))⁻¹ = 1 := by
      simpa only [PresentedGroup.of_eq_mk_of, map_mul, map_inv] using hrel
    have heq := eq_of_mul_inv_eq_one hrel'
    rw [hL x, hR x, P.vertexHom_ω T e cc, P.vertexHom_α T e cc, heq]
  have hLR : L = R := MonoidHom.eq_of_eqOn_dense
    (P.closure_edgeGenerator_eq_top (Γ.toGeomEdge e)) hgen
  rw [← hL c, ← hR c, hLR]

/-- The generator map defining the homomorphism from the presented group to `π₁(𝔸, T)`. -/
private noncomputable def genMap (P : 𝔸.Presentation) (T : Set Γ.E) : P.Gen → 𝔸.π₁Tree T
  | Sum.inl p => π₁Tree.of T p.1 ((P.presentation p.1).symm (PresentedGroup.of p.2))
  | Sum.inr e => π₁Tree.edge T e

/-- The lift of a vertex word under `genMap`. -/
private theorem lift_genMap_vertex (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (w : FreeGroup (P.generator v)) :
    FreeGroup.lift (P.genMap T ∘ fun s => (Sum.inl ⟨v, s⟩ : P.Gen)) w =
      π₁Tree.of T v ((P.presentation v).symm (PresentedGroup.mk (P.relator v) w)) := by
  have h : FreeGroup.lift (P.genMap T ∘ fun s => (Sum.inl ⟨v, s⟩ : P.Gen)) =
      ((π₁Tree.of T v).comp ((P.presentation v).symm).toMonoidHom).comp
        (PresentedGroup.mk (P.relator v)) := by
    refine FreeGroup.ext_hom _ _ fun s => ?_
    simp only [Function.comp_apply, FreeGroup.lift_apply_of, genMap, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    rw [PresentedGroup.of_eq_mk_of]
  rw [h]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- The homomorphism from the presented group to `π₁(𝔸, T)`. -/
private noncomputable def toπ₁Tree (P : 𝔸.Presentation) (T : Set Γ.E) :
    PresentedGroup (P.rels T) →* 𝔸.π₁Tree T :=
  PresentedGroup.toGroup (f := P.genMap T) (by
    intro r hr
    rcases (P.mem_rels_iff T).mp hr with
      ⟨v, w, hw, rfl⟩ | ⟨e, rfl⟩ | ⟨e, c, rfl⟩ | ⟨e, he, rfl⟩
    · rw [FreeGroup.lift_map]
      rw [lift_genMap_vertex]
      have hkill : PresentedGroup.mk (P.relator v) w = 1 :=
        PresentedGroup.one_of_mem (rels := P.relator v) hw
      rw [hkill, map_one, map_one]
    · simp [genMap]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genMap]
      rw [FreeGroup.lift_map, FreeGroup.lift_map]
      rw [lift_genMap_vertex, lift_genMap_vertex]
      rw [← P.presentation_ω e c, ← P.presentation_α e c]
      simp only [MulEquiv.symm_apply_apply]
      rw [π₁Tree.edge_mul_of_ω_mul_edge_inv, mul_inv_cancel]
    · simp [genMap, π₁Tree.edge_eq_one he])

/-- The vertex generator values of `toπ₁Tree`. -/
private theorem toπ₁Tree_of_vertex (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (s : P.generator v) :
    P.toπ₁Tree T (PresentedGroup.of (Sum.inl ⟨v, s⟩)) =
      π₁Tree.of T v ((P.presentation v).symm (PresentedGroup.of s)) := by
  simp [toπ₁Tree, genMap]

/-- The dart values of `toπ₁Tree`. -/
private theorem toπ₁Tree_of_edge (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E) :
    P.toπ₁Tree T (PresentedGroup.of (Sum.inr e)) = π₁Tree.edge T e := by
  simp [toπ₁Tree, genMap]

/-- The homomorphism from `π₁(𝔸, T)` to the presented group. -/
private noncomputable def fromπ₁Tree (P : 𝔸.Presentation) (T : Set Γ.E) :
    𝔸.π₁Tree T →* PresentedGroup (P.rels T) :=
  π₁Tree.lift (P.vertexHom T) (fun e => PresentedGroup.of (Sum.inr e))
    (fun e he => PresentedGroup.one_of_mem (P.mem_rels_tree T he))
    (fun e => by
      have h := PresentedGroup.one_of_mem (P.mem_rels_rev T e)
      have h' : PresentedGroup.of (rels := P.rels T) (Sum.inr (Γ.rev e) : P.Gen) *
          PresentedGroup.of (rels := P.rels T) (Sum.inr e : P.Gen) = 1 := by
        simpa only [PresentedGroup.of_eq_mk_of, map_mul] using h
      exact mul_eq_one_iff_eq_inv.mp h')
    (fun e c => P.of_mul_vertexHom_ω_mul_of_inv T e c)

/-- `fromπ₁Tree` restricts to `vertexHom` on a vertex group. -/
private theorem fromπ₁Tree_of (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    P.fromπ₁Tree T (π₁Tree.of T v a) = P.vertexHom T v a :=
  π₁Tree.lift_of (𝔸 := 𝔸) (T := T) (P.vertexHom T) _ _ _ _ v a

/-- `fromπ₁Tree` sends a dart generator to the corresponding dart generator. -/
private theorem fromπ₁Tree_edge (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E) :
    P.fromπ₁Tree T (π₁Tree.edge T e) =
      PresentedGroup.of (rels := P.rels T) (Sum.inr e) :=
  π₁Tree.lift_edge (𝔸 := 𝔸) (T := T) (P.vertexHom T) _ _ _ _ e

/-- `toπ₁Tree` sends the induced image of a vertex group back to the vertex group. -/
private theorem toπ₁Tree_vertexHom (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    P.toπ₁Tree T (P.vertexHom T v a) = π₁Tree.of T v a := by
  have hcomp : (P.toπ₁Tree T).comp (P.vertexPresentationHom T v) =
      (π₁Tree.of T v).comp ((P.presentation v).symm).toMonoidHom := by
    refine PresentedGroup.ext fun s => ?_
    simp only [MonoidHom.comp_apply, vertexPresentationHom_of, toπ₁Tree_of_vertex,
      MulEquiv.coe_toMonoidHom]
  calc
    P.toπ₁Tree T (P.vertexHom T v a)
        = ((P.toπ₁Tree T).comp (P.vertexPresentationHom T v)) (P.presentation v a) := by
          rw [vertexHom_apply, MonoidHom.comp_apply]
    _ = (π₁Tree.of T v) ((P.presentation v).symm (P.presentation v a)) := by
          rw [hcomp]
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    _ = π₁Tree.of T v a := by rw [MulEquiv.symm_apply_apply]

/-- The composite `fromπ₁Tree ∘ toπ₁Tree` is the identity on the presented group. -/
private theorem fromπ₁Tree_comp_toπ₁Tree (P : 𝔸.Presentation) (T : Set Γ.E) :
    (P.fromπ₁Tree T).comp (P.toπ₁Tree T) = MonoidHom.id (PresentedGroup (P.rels T)) := by
  refine PresentedGroup.ext fun x => ?_
  cases x with
  | inl p =>
    obtain ⟨v, s⟩ := p
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [P.toπ₁Tree_of_vertex T v s,
      P.fromπ₁Tree_of T v ((P.presentation v).symm (PresentedGroup.of s)),
      P.vertexHom_presentation_symm_of T v s]
  | inr e =>
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [P.toπ₁Tree_of_edge T e, P.fromπ₁Tree_edge T e]

/-- The composite `toπ₁Tree ∘ fromπ₁Tree` is the identity on `π₁(𝔸, T)`. -/
private theorem toπ₁Tree_comp_fromπ₁Tree (P : 𝔸.Presentation) (T : Set Γ.E) :
    (P.toπ₁Tree T).comp (P.fromπ₁Tree T) = MonoidHom.id (𝔸.π₁Tree T) := by
  refine π₁Tree.hom_ext (fun v => MonoidHom.ext fun a => ?_) fun e => ?_
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [P.fromπ₁Tree_of T v a, P.toπ₁Tree_vertexHom T v a]
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [P.fromπ₁Tree_edge T e, P.toπ₁Tree_of_edge T e]

/-- The isomorphism from the presented group on `(Σ v, S_v) ⊕ Γ.E` to `π₁(𝔸, T)`, sending
a vertex generator `s ∈ S_v` to `of v` applied to the element of `A_v` represented by `s`
under `presentation v`, and a dart generator `e` to `edge e`. -/
noncomputable def equivπ₁Tree (P : 𝔸.Presentation) (T : Set Γ.E) :
    PresentedGroup (P.rels T) ≃* 𝔸.π₁Tree T :=
  MonoidHom.toMulEquiv (P.toπ₁Tree T) (P.fromπ₁Tree T)
    (P.fromπ₁Tree_comp_toπ₁Tree T) (P.toπ₁Tree_comp_fromπ₁Tree T)

/-- The function underlying `equivπ₁Tree` is `toπ₁Tree`. -/
private theorem coe_equivπ₁Tree (P : 𝔸.Presentation) (T : Set Γ.E) :
    ⇑(P.equivπ₁Tree T) = P.toπ₁Tree T := by
  rw [equivπ₁Tree, MonoidHom.toMulEquiv_apply]

/-- The function underlying the inverse of `equivπ₁Tree` is `fromπ₁Tree`. -/
private theorem coe_equivπ₁Tree_symm (P : 𝔸.Presentation) (T : Set Γ.E) :
    ⇑(P.equivπ₁Tree T).symm = P.fromπ₁Tree T := by
  rw [equivπ₁Tree, MonoidHom.toMulEquiv_symm_apply]

/-- `equivπ₁Tree` sends a vertex generator `s ∈ S_v` to `of v` applied to the element of `A_v`
represented by `s` under `presentation v`. -/
@[simp] theorem equivπ₁Tree_of_vertex (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (s : P.generator v) :
    P.equivπ₁Tree T (PresentedGroup.of (Sum.inl ⟨v, s⟩)) =
      π₁Tree.of T v ((P.presentation v).symm (PresentedGroup.of s)) := by
  rw [coe_equivπ₁Tree, P.toπ₁Tree_of_vertex]

/-- `equivπ₁Tree` sends a dart generator `e` to `edge e`. -/
@[simp] theorem equivπ₁Tree_of_edge (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E) :
    P.equivπ₁Tree T (PresentedGroup.of (Sum.inr e)) = π₁Tree.edge T e := by
  rw [coe_equivπ₁Tree, P.toπ₁Tree_of_edge]

/-- `equivπ₁Tree` sends `vertexHom` to the corresponding element of `π₁(𝔸, T)`. -/
@[simp] theorem equivπ₁Tree_vertexHom (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    P.equivπ₁Tree T (P.vertexHom T v a) = π₁Tree.of T v a := by
  rw [coe_equivπ₁Tree, P.toπ₁Tree_vertexHom]

/-- `equivπ₁Tree.symm` restricts to `vertexHom` on a vertex group. -/
@[simp] theorem equivπ₁Tree_symm_of (P : 𝔸.Presentation) (T : Set Γ.E) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    (P.equivπ₁Tree T).symm (π₁Tree.of T v a) = P.vertexHom T v a := by
  rw [coe_equivπ₁Tree_symm, P.fromπ₁Tree_of]

/-- `equivπ₁Tree.symm` sends a dart generator to the corresponding presented generator. -/
@[simp] theorem equivπ₁Tree_symm_edge (P : 𝔸.Presentation) (T : Set Γ.E) (e : Γ.E) :
    (P.equivπ₁Tree T).symm (π₁Tree.edge T e) =
      PresentedGroup.of (rels := P.rels T) (Sum.inr e) := by
  rw [coe_equivπ₁Tree_symm, P.fromπ₁Tree_edge]

end Presentation

end TauCeti.PreGraphOfGroups
