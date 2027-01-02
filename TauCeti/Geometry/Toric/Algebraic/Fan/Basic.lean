/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Order.Preorder.Finite
public import TauCeti.Geometry.Convex.Cone.Face.Basic
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

/-!
# Finite fans of toric cones and their morphisms

A *fan* is the combinatorial datum from which a toric variety is glued: a finite family of toric
cones in one real vector space, closed under passing to faces, and such that the intersection of
any two members is a face of each of them. This file defines fans and their morphisms, computes
the elementary consequences of the axioms, and proves the functoriality of the support.

The two axioms have complementary roles. Closure under faces makes the affine charts of a fan
overlap in charts of the same family, and the intersection axiom makes those overlaps open
immersions on both sides. Together they force the zero cone into every nonempty fan, which is why
every affine chart of a fan contains the dense torus.

## Main declarations

* `TauCeti.Toric.Fan`: a finite fan of toric cones for a lattice map `i : N →+ V`.
* `TauCeti.Toric.Fan.inf_mem` and `TauCeti.Toric.Fan.bot_mem`: the intersection of two cones of a
  fan is again one, and the zero cone belongs to every nonempty fan.
* `TauCeti.Toric.Fan.support` and `TauCeti.Toric.Fan.IsComplete`: the union of the cones of a fan,
  and the condition that it fills the ambient real vector space. A complete fan has a cone spanning
  the ambient space, `TauCeti.Toric.Fan.IsComplete.exists_mem_cones_span_eq_top`.
* `TauCeti.Toric.Fan.ofCone`: the faces of a single toric cone form a fan, whose support is that
  cone. This is the fan of an affine toric variety. Its cones, ordered by inclusion, are the face
  lattice of the cone, `TauCeti.Toric.Fan.conesOfConeOrderIso`.
* `TauCeti.Toric.Fan.ofCones`: the faces of finitely many toric cones, any two of which meet in a
  face of each, form a fan, whose support is the union of those cones.
* `TauCeti.Toric.Fan.subfan`: a subset of the cones of a fan which is closed under faces is a fan,
  and `TauCeti.Toric.Fan.ofCone_eq_subfan` identifies the subfan of the faces of a cone of a fan
  with the fan of that cone. A subfan of a subfan is a subfan of the ambient fan,
  `TauCeti.Toric.Fan.subfan_subfan`. The cones not containing a given cone form a subfan,
  `TauCeti.Toric.Fan.setOf_not_le_closedUnderFaces`.
* `TauCeti.Toric.FanHom`: a morphism of fans, namely a map of the integral vectors, a compatible
  real-linear map, and the condition that every source cone lands in some target cone.
* `TauCeti.Toric.FanHom.realMap_eq`: the real-linear part of a fan morphism is determined by its
  integral part, so `TauCeti.Toric.FanHom.ext` needs only the latter.
* `TauCeti.Toric.FanHom.id`, `TauCeti.Toric.FanHom.comp` and the identity, unit and associativity
  laws they satisfy.
* `TauCeti.Toric.Fan.subfanInclusion`: the inclusion of a subfan, with
  `TauCeti.Toric.Fan.subfanInclusion_self` and
  `TauCeti.Toric.Fan.subfanInclusion_comp_subfanInclusion` making these inclusions functorial for
  nested subfans.
* `TauCeti.Toric.FanHom.mapsTo_support`: a fan morphism maps the support of its source into the
  support of its target.
* `TauCeti.Toric.FanHom.exists_isLeast_cone`: the target cones containing the image of a given
  source cone have a least element, so a fan morphism has a well-defined cone-by-cone description.
  `TauCeti.Toric.FanHom.leastCone` names that least target cone, and
  `TauCeti.Toric.FanHom.leastCone_mono` records its monotonicity, while
  `TauCeti.Toric.FanHom.leastCone_isFaceOf` transports face inclusions to the least cones.

## Implementation notes

Closure under faces is stated with Mathlib's `PointedCone.IsFaceOf` rather than with its bundled
face lattice `PointedCone.Face`; the two are interchangeable, and the unbundled form avoids a
coercion at every use site.

Only the left half `(σ ⊓ τ).IsFaceOf σ` of the intersection axiom is a field: its right half is
the same statement with the two cones exchanged, and `TauCeti.Toric.Fan.inf_isFaceOf_right`
derives it.

The body of `TauCeti.Toric.Fan.subfan` is exposed, so that a subfan of a subfan is by definition
the subfan of the ambient fan on the same cones (`TauCeti.Toric.Fan.subfan_subfan`), and the
subfan of a fan on all of its cones is the fan itself (`TauCeti.Toric.Fan.subfan_self`). The
functoriality of subfan inclusions and of the maps they induce is stated across these definitional
equalities of fans.

A `Fan` carries the proof that its ambient lattice map is an integral lattice. This makes the
real-linear extension of a map of integral vectors exist and be unique, so the real-linear part of
a fan morphism is determined by its integral part rather than being an independent choice.

## References

The mathematics is §1.4 of W. Fulton, *Introduction to Toric Varieties*, and §3.1 of D. Cox,
J. Little and H. Schenck, *Toric Varieties*.
-/

public section

namespace TauCeti.Toric

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V]
  [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
  {σ τ : PointedCone ℝ V}

/-- A *finite fan* for the lattice map `i : N →+ V` is a finite family of toric cones in `V`,
closed under passing to faces, whose pairwise intersections are faces of both members. -/
structure Fan (i : N →+ V) where
  /-- The ambient map of integral vectors is an integral lattice. -/
  lattice : IsIntegralLattice i
  /-- The cones of the fan. -/
  cones : Set (PointedCone ℝ V)
  /-- A fan has finitely many cones. -/
  finite_cones : cones.Finite
  /-- Every cone of a fan is a toric cone. -/
  isToricCone : ∀ ⦃σ⦄, σ ∈ cones → IsToricCone i σ
  /-- The cones of a fan are closed under passing to faces. -/
  mem_of_isFaceOf : ∀ ⦃σ τ⦄, σ ∈ cones → τ.IsFaceOf σ → τ ∈ cones
  /-- The intersection of two cones of a fan is a face of the first one. Exchanging the two cones
  gives the same statement for the second one, so only this half is a field. -/
  inf_isFaceOf_left : ∀ ⦃σ τ⦄, σ ∈ cones → τ ∈ cones → (σ ⊓ τ).IsFaceOf σ

namespace Fan

variable (Φ : Fan i)

/-- A fan is determined by its set of cones. -/
@[ext]
theorem ext {Φ Ψ : Fan i} (h : Φ.cones = Ψ.cones) : Φ = Ψ := by
  cases Φ with | mk _ C _ _ _ _ =>
  cases Ψ with | mk _ D _ _ _ _ =>
  obtain rfl : C = D := h
  rfl

/-- The intersection of two cones of a fan is a face of the second one. -/
theorem inf_isFaceOf_right (hσ : σ ∈ Φ.cones) (hτ : τ ∈ Φ.cones) :
    (σ ⊓ τ).IsFaceOf τ :=
  inf_comm σ τ ▸ Φ.inf_isFaceOf_left hτ hσ

/-- The intersection of two cones of a fan is again a cone of the fan: it is a face of each of
them, and the cones of a fan are closed under faces. -/
theorem inf_mem (hσ : σ ∈ Φ.cones) (hτ : τ ∈ Φ.cones) :
    σ ⊓ τ ∈ Φ.cones :=
  Φ.mem_of_isFaceOf hσ (Φ.inf_isFaceOf_left hσ hτ)

/-- The cones of a fan form a meet-semilattice under inclusion, with intersection as meet. -/
instance : SemilatticeInf Φ.cones :=
  Subtype.semilatticeInf fun _ _ ↦ Φ.inf_mem

/-- Coercing the intersection of two fan cones gives their intersection as pointed cones. -/
@[simp, norm_cast] theorem coe_inf (σ τ : Φ.cones) :
    ((σ ⊓ τ : Φ.cones) : PointedCone ℝ V) = σ.val ⊓ τ.val := rfl

/-- A fan has finitely many cones. -/
instance : Finite Φ.cones := Φ.finite_cones.to_subtype

/-- An inclusion of cones of a fan is a face inclusion: if `τ ≤ σ`, then `τ = τ ⊓ σ` is a face
of `σ`. -/
theorem isFaceOf_of_le (hσ : σ ∈ Φ.cones) (hτ : τ ∈ Φ.cones) (h : τ ≤ σ) : τ.IsFaceOf σ :=
  inf_eq_left.2 h ▸ Φ.inf_isFaceOf_right hτ hσ

/-- A nonempty fan contains the zero cone. Its affine chart is the dense torus, which is therefore
an open subset of every chart of the fan. -/
theorem bot_mem (hσ : σ ∈ Φ.cones) : (⊥ : PointedCone ℝ V) ∈ Φ.cones :=
  Φ.mem_of_isFaceOf hσ (Φ.isToricCone hσ).salient.bot_isFaceOf

/-! ### Support and completeness -/

/-- The *support* of a fan is the union of its cones. -/
def support : Set V := ⋃ σ ∈ Φ.cones, (σ : Set V)

/-- A point lies in the support of a fan exactly when some cone of the fan contains it. -/
@[simp]
theorem mem_support {x : V} : x ∈ Φ.support ↔ ∃ σ ∈ Φ.cones, x ∈ σ := by
  simp [support]

theorem subset_support (hσ : σ ∈ Φ.cones) : (σ : Set V) ⊆ Φ.support :=
  fun _ hx ↦ Φ.mem_support.2 ⟨σ, hσ, hx⟩

/-- The origin lies in the support of every nonempty fan. -/
theorem zero_mem_support (hσ : σ ∈ Φ.cones) : (0 : V) ∈ Φ.support :=
  Φ.mem_support.2 ⟨σ, hσ, zero_mem σ⟩

/-- A fan is *complete* when its cones cover the ambient real vector space. -/
def IsComplete : Prop := Φ.support = Set.univ

/-- Completeness, spelled pointwise. -/
@[simp]
theorem isComplete_iff : Φ.IsComplete ↔ ∀ x : V, ∃ σ ∈ Φ.cones, x ∈ σ := by
  simp [IsComplete, Set.eq_univ_iff_forall]

variable {Φ} in
/-- A complete fan is nonempty: some cone contains the origin. In particular, the empty fan is
not complete. -/
theorem IsComplete.nonempty_cones (h : Φ.IsComplete) : Nonempty Φ.cones :=
  let ⟨σ, hσ, _⟩ := Φ.isComplete_iff.1 h 0
  ⟨⟨σ, hσ⟩⟩

variable {Φ} in
/-- A complete fan has a cone whose real span is the whole ambient space: a real vector space is
not a finite union of proper subspaces. -/
theorem IsComplete.exists_mem_cones_span_eq_top (h : Φ.IsComplete) :
    ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤ := by
  have hcover : ⋃ σ : Φ.cones, (Submodule.span ℝ (σ.val : Set V) : Set V) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨σ, hσ, hx⟩ := Φ.isComplete_iff.1 h x
    exact Set.mem_iUnion.2 ⟨⟨σ, hσ⟩, Submodule.subset_span hx⟩
  obtain ⟨σ, hσ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  exact ⟨σ.val, σ.property, hσ⟩

/-! ### The fan of a single cone -/

/-- The faces of a toric cone form a fan, the fan of the affine toric variety of that cone. -/
def ofCone (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) : Fan i where
  lattice := hi
  cones := {τ | τ.IsFaceOf σ}
  finite_cones := by
    have : Finite σ.Face := PointedCone.FG.finite_face hσ.fg
    have hrange : {τ : PointedCone ℝ V | τ.IsFaceOf σ} =
        Set.range fun F : σ.Face ↦ F.toPointedCone := by
      ext τ
      exact ⟨fun h ↦ ⟨⟨τ, h⟩, rfl⟩, fun ⟨F, hF⟩ ↦ hF ▸ F.isFaceOf⟩
    exact hrange ▸ Set.finite_range _
  isToricCone _ hτ := hσ.of_isFaceOf hτ
  mem_of_isFaceOf _ _ hτ hυ := hυ.trans hτ
  inf_isFaceOf_left _ _ hτ hυ :=
    (PointedCone.IsFaceOf.isFaceOf_iff_le (hτ.inf_left hυ) hτ).2 inf_le_left

/-- The cones of the fan of a cone are exactly the faces of that cone. -/
@[simp]
theorem mem_ofCone_cones (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    τ ∈ (ofCone hi hσ).cones ↔ τ.IsFaceOf σ := Iff.rfl

/-- The cones of the fan of a cone, ordered by inclusion, are its face lattice. -/
def conesOfConeOrderIso (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    (ofCone hi hσ).cones ≃o σ.Face where
  toFun τ := ⟨τ, (mem_ofCone_cones hi hσ).1 τ.property⟩
  invFun F := ⟨F.toPointedCone, (mem_ofCone_cones hi hσ).2 F.isFaceOf⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem toPointedCone_conesOfConeOrderIso (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (τ : (ofCone hi hσ).cones) :
    (conesOfConeOrderIso hi hσ τ).toPointedCone = (τ : PointedCone ℝ V) := (rfl)

@[simp]
theorem coe_conesOfConeOrderIso_symm (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (F : σ.Face) : ((conesOfConeOrderIso hi hσ).symm F : PointedCone ℝ V) = F.toPointedCone :=
  (rfl)

/-- The fan of a single toric cone is nonempty, as it contains the cone itself. -/
instance nonempty_cones_ofCone (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    Nonempty (ofCone hi hσ).cones :=
  ⟨⟨σ, (mem_ofCone_cones hi hσ).2 (PointedCone.IsFaceOf.refl σ)⟩⟩

/-- The support of the fan of a cone is that cone. -/
@[simp]
theorem support_ofCone (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    (ofCone hi hσ).support = (σ : Set V) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨τ, hτ, hxτ⟩ := (ofCone hi hσ).mem_support.1 hx
    exact hτ.le hxτ
  · exact (ofCone hi hσ).subset_support (PointedCone.IsFaceOf.refl σ) hx

/-! ### The fan generated by finitely many cones -/

section OfCones

variable (hi : IsIntegralLattice i) (S : Set (PointedCone ℝ V)) (hS : S.Finite)
  (hSt : ∀ ⦃σ⦄, σ ∈ S → IsToricCone i σ)
  (hSinf : ∀ ⦃σ τ⦄, σ ∈ S → τ ∈ S → (σ ⊓ τ).IsFaceOf σ)

/-- The faces of finitely many toric cones form a fan, provided that any two of these cones meet
in a face of each. -/
def ofCones : Fan i where
  lattice := hi
  cones := {τ | ∃ σ ∈ S, τ.IsFaceOf σ}
  finite_cones := by
    have hcones : {τ : PointedCone ℝ V | ∃ σ ∈ S, τ.IsFaceOf σ} =
        ⋃ σ ∈ S, {τ | τ.IsFaceOf σ} := by
      ext
      simp
    rw [hcones]
    exact hS.biUnion fun σ hσ ↦ (ofCone hi (hSt hσ)).finite_cones
  isToricCone := by
    rintro τ ⟨σ, hσ, hτσ⟩
    exact (hSt hσ).of_isFaceOf hτσ
  mem_of_isFaceOf := by
    rintro τ υ ⟨σ, hσ, hτσ⟩ hυτ
    exact ⟨σ, hσ, hυτ.trans hτσ⟩
  inf_isFaceOf_left := by
    rintro σ' τ' ⟨σ, hσ, hσ'⟩ ⟨τ, hτ, hτ'⟩
    -- `τ' ⊓ (σ ⊓ τ)` is a face of `τ` inside its face `σ ⊓ τ`, hence a face of `σ ⊓ τ` and so
    -- of `σ`. Its intersection with `σ'` is `σ' ⊓ τ'`.
    have hστ : (σ ⊓ τ).IsFaceOf τ := inf_comm σ τ ▸ hSinf hτ hσ
    have h : (τ' ⊓ (σ ⊓ τ)).IsFaceOf σ :=
      ((PointedCone.IsFaceOf.isFaceOf_iff_le (hτ'.inf_left hστ) hστ).2 inf_le_right).trans
        (hSinf hσ hτ)
    have heq : σ' ⊓ (τ' ⊓ (σ ⊓ τ)) = σ' ⊓ τ' :=
      le_antisymm (inf_le_inf_left _ inf_le_left)
        (le_inf inf_le_left (le_inf inf_le_right
          (le_inf (inf_le_left.trans hσ'.le) (inf_le_right.trans hτ'.le))))
    exact (PointedCone.IsFaceOf.isFaceOf_iff_le (heq ▸ hσ'.inf_left h) hσ').2 inf_le_left

/-- The cones of the fan generated by finitely many cones are the faces of those cones. -/
@[simp]
theorem mem_ofCones_cones : τ ∈ (ofCones hi S hS hSt hSinf).cones ↔ ∃ σ ∈ S, τ.IsFaceOf σ :=
  Iff.rfl

/-- The generating cones belong to the fan they generate. -/
theorem subset_ofCones_cones : S ⊆ (ofCones hi S hS hSt hSinf).cones :=
  fun σ hσ ↦ ⟨σ, hσ, PointedCone.IsFaceOf.refl σ⟩

/-- The support of the fan generated by finitely many cones is their union. -/
@[simp]
theorem support_ofCones : (ofCones hi S hS hSt hSinf).support = ⋃ σ ∈ S, (σ : Set V) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨τ, ⟨σ, hσ, hτσ⟩, hxτ⟩ := (ofCones hi S hS hSt hSinf).mem_support.1 hx
    exact Set.mem_biUnion hσ (hτσ.le hxτ)
  · obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.1 hx
    exact (ofCones hi S hS hSt hSinf).subset_support
      (subset_ofCones_cones hi S hS hSt hSinf hσ) hxσ

end OfCones

/-! ### Subfans -/

variable (S : Set (PointedCone ℝ V)) (hS : S ⊆ Φ.cones)
  (hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S)

/-- A subset of the cones of a fan which is itself closed under passing to faces is a fan. -/
@[expose] def subfan : Fan i where
  lattice := Φ.lattice
  cones := S
  finite_cones := Φ.finite_cones.subset hS
  isToricCone _ hσ := Φ.isToricCone (hS hσ)
  mem_of_isFaceOf _ _ hσ hτ := hface hσ hτ
  inf_isFaceOf_left _ _ hσ hτ := Φ.inf_isFaceOf_left (hS hσ) (hS hτ)

/-- The cones of a subfan are the chosen subset. -/
@[simp]
theorem subfan_cones : (Φ.subfan S hS hface).cones = S := (rfl)

/-- The empty subfan of a fan has no cones. -/
instance (hS : ∅ ⊆ Φ.cones) (hface : ∀ ⦃σ τ⦄, σ ∈ (∅ : Set (PointedCone ℝ V)) →
    τ.IsFaceOf σ → τ ∈ (∅ : Set (PointedCone ℝ V))) : IsEmpty (Φ.subfan ∅ hS hface).cones :=
  Set.isEmpty_coe_sort.2 rfl

/-- A subfan uses the ambient fan's integral lattice. -/
@[simp]
theorem subfan_lattice : (Φ.subfan S hS hface).lattice = Φ.lattice := (rfl)

/-- The support of a subfan is contained in the support of the ambient fan. -/
theorem support_subfan_subset : (Φ.subfan S hS hface).support ⊆ Φ.support := by
  intro x hx
  obtain ⟨σ, hσ, hxσ⟩ := (Φ.subfan S hS hface).mem_support.1 hx
  exact Φ.subset_support (hS hσ) hxσ

/-- The subfan of a fan on all of its cones is the fan itself. -/
@[simp]
theorem subfan_self : Φ.subfan Φ.cones subset_rfl Φ.mem_of_isFaceOf = Φ := (rfl)

/-- A subfan of a subfan is the subfan of the ambient fan on the same cones. -/
@[simp]
theorem subfan_subfan (T : Set (PointedCone ℝ V)) (hT : T ⊆ (Φ.subfan S hS hface).cones)
    (hfaceT : ∀ ⦃σ τ⦄, σ ∈ T → τ.IsFaceOf σ → τ ∈ T) :
    (Φ.subfan S hS hface).subfan T hT hfaceT =
      Φ.subfan T ((hT.trans (Φ.subfan_cones S hS hface).subset).trans hS) hfaceT :=
  (rfl)

/-- The faces of a cone of a fan are again cones of the fan, so they form a subfan of it. -/
theorem isFaceOf_subset_cones (hσ : σ ∈ Φ.cones) :
    {τ : PointedCone ℝ V | τ.IsFaceOf σ} ⊆ Φ.cones :=
  fun _ hτ ↦ Φ.mem_of_isFaceOf hσ hτ

/-- The cones of a fan not containing a given cone are cones of the fan. -/
theorem setOf_not_le_subset_cones (σ : PointedCone ℝ V) :
    {τ | τ ∈ Φ.cones ∧ ¬σ ≤ τ} ⊆ Φ.cones :=
  fun _ hτ ↦ hτ.1

/-- The cones of a fan not containing a given cone are closed under faces, so they form a subfan of
it. -/
theorem setOf_not_le_closedUnderFaces (σ : PointedCone ℝ V) :
    ∀ ⦃τ υ⦄, τ ∈ {τ | τ ∈ Φ.cones ∧ ¬σ ≤ τ} → υ.IsFaceOf τ → υ ∈ {τ | τ ∈ Φ.cones ∧ ¬σ ≤ τ} :=
  fun _ _ hτ hυ ↦ ⟨Φ.mem_of_isFaceOf hτ.1 hυ, fun h ↦ hτ.2 (h.trans hυ.le)⟩

/-- The subfan of the faces of a cone of a fan is the fan of that cone. -/
theorem ofCone_eq_subfan (hσ : σ ∈ Φ.cones) :
    ofCone Φ.lattice (Φ.isToricCone hσ) =
      Φ.subfan {τ | τ.IsFaceOf σ} (Φ.isFaceOf_subset_cones hσ) fun _ _ hτ hυ ↦ hυ.trans hτ :=
  Fan.ext rfl

/-- A fan is simplicial when all its cones are simplicial. -/
def IsSimplicial : Prop := ∀ ⦃σ⦄, σ ∈ Φ.cones → σ.IsSimplicial

@[simp]
theorem isSimplicial_iff {Φ : Fan i} : Φ.IsSimplicial ↔ ∀ ⦃σ⦄, σ ∈ Φ.cones → σ.IsSimplicial :=
  Iff.rfl

/-- A subfan of a simplicial fan is simplicial. -/
theorem IsSimplicial.subfan {Φ : Fan i} (hΦ : Φ.IsSimplicial) (S : Set (PointedCone ℝ V))
    (hS : S ⊆ Φ.cones) (hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S) :
    (Φ.subfan S hS hface).IsSimplicial := fun _ hσ ↦ hΦ (hS (by rwa [Φ.subfan_cones] at hσ))

end Fan

/-! ### Morphisms of fans -/

/-- A *morphism of fans* is a map of the integral vectors together with the compatible real-linear
map, subject to the condition that every cone of the source lands inside some cone of the
target. -/
structure FanHom (Φ : Fan i) (Ψ : Fan i') where
  /-- The underlying map of integral vectors. -/
  latticeMap : N →+ N'
  /-- The real-linear map extending `latticeMap`. -/
  realMap : V →ₗ[ℝ] V'
  /-- The two maps agree on integral vectors. -/
  map_lattice : ∀ n, realMap (i n) = i' (latticeMap n)
  /-- Every cone of the source fan is carried into a cone of the target fan. -/
  map_cone : ∀ ⦃σ⦄, σ ∈ Φ.cones → ∃ τ ∈ Ψ.cones, σ.map realMap ≤ τ

namespace FanHom

variable {Φ : Fan i} {Ψ : Fan i'}

/-- The real-linear part of a fan morphism is the scalar extension of its integral part. It is
therefore determined by the integral part rather than being an independent choice. -/
theorem realMap_eq (f : FanHom Φ Ψ) : f.realMap = Φ.lattice.extend i' f.latticeMap :=
  Φ.lattice.eq_extend f.map_lattice

/-- A fan morphism is determined by its map of integral vectors. -/
@[ext]
theorem ext {f g : FanHom Φ Ψ} (h : f.latticeMap = g.latticeMap) : f = g := by
  have hr : f.realMap = g.realMap := by rw [f.realMap_eq, g.realMap_eq, h]
  cases f with | mk fl fr _ _ =>
  cases g with | mk gl gr _ _ =>
  obtain rfl : fl = gl := h
  obtain rfl : fr = gr := hr
  rfl

/-- Build a fan morphism from a map of integral vectors alone, using that its real-linear part is
forced to be the scalar extension. -/
noncomputable def ofLatticeMap (Φ : Fan i) (Ψ : Fan i') (f : N →+ N')
    (hf : ∀ ⦃σ⦄, σ ∈ Φ.cones → ∃ τ ∈ Ψ.cones, σ.map (Φ.lattice.extend i' f) ≤ τ) :
    FanHom Φ Ψ where
  latticeMap := f
  realMap := Φ.lattice.extend i' f
  map_lattice n := Φ.lattice.extend_apply i' f n
  map_cone := hf

/-- The integral part of a fan morphism built from a map of integral vectors is that map. -/
@[simp]
theorem ofLatticeMap_latticeMap (Φ : Fan i) (Ψ : Fan i') (f : N →+ N')
    (hf : ∀ ⦃σ⦄, σ ∈ Φ.cones → ∃ τ ∈ Ψ.cones, σ.map (Φ.lattice.extend i' f) ≤ τ) :
    (ofLatticeMap Φ Ψ f hf).latticeMap = f := (rfl)

/-- The real-linear part of a fan morphism built from a map of integral vectors is the scalar
extension of that map. -/
@[simp]
theorem ofLatticeMap_realMap (Φ : Fan i) (Ψ : Fan i') (f : N →+ N')
    (hf : ∀ ⦃σ⦄, σ ∈ Φ.cones → ∃ τ ∈ Ψ.cones, σ.map (Φ.lattice.extend i' f) ≤ τ) :
    (ofLatticeMap Φ Ψ f hf).realMap = Φ.lattice.extend i' f := (rfl)

/-- The identity morphism of a fan. -/
protected def id (Φ : Fan i) : FanHom Φ Φ where
  latticeMap := AddMonoidHom.id N
  realMap := LinearMap.id
  map_lattice _ := rfl
  map_cone _ hσ := ⟨_, hσ, (PointedCone.map_id _).le⟩

/-- The integral part of the identity morphism is the identity. -/
@[simp]
theorem id_latticeMap (Φ : Fan i) : (FanHom.id Φ).latticeMap = AddMonoidHom.id N := (rfl)

/-- The real-linear part of the identity morphism is the identity. -/
@[simp]
theorem id_realMap (Φ : Fan i) : (FanHom.id Φ).realMap = LinearMap.id := (rfl)

section Comp

variable {N'' V'' : Type*} [AddCommGroup N''] [AddCommGroup V''] [Module ℝ V'']
  {i'' : N'' →+ V''} {Ω : Fan i''}

/-- The composite of two fan morphisms. -/
def comp (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) : FanHom Φ Ω where
  latticeMap := g.latticeMap.comp f.latticeMap
  realMap := g.realMap ∘ₗ f.realMap
  map_lattice n := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AddMonoidHom.coe_comp]
    rw [f.map_lattice, g.map_lattice]
  map_cone σ hσ := by
    obtain ⟨τ, hτ, hστ⟩ := f.map_cone hσ
    obtain ⟨υ, hυ, hτυ⟩ := g.map_cone hτ
    refine ⟨υ, hυ, ?_⟩
    rw [← PointedCone.map_map]
    exact (Submodule.map_mono hστ).trans hτυ

/-- The integral part of a composite is the composite of the integral parts. -/
@[simp]
theorem comp_latticeMap (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) :
    (g.comp f).latticeMap = g.latticeMap.comp f.latticeMap := (rfl)

/-- The real-linear part of a composite is the composite of the real-linear parts. -/
@[simp]
theorem comp_realMap (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) :
    (g.comp f).realMap = g.realMap ∘ₗ f.realMap := (rfl)

/-- The identity morphism is a right unit for composition. -/
@[simp]
theorem comp_id (f : FanHom Φ Ψ) : f.comp (FanHom.id Φ) = f := ext rfl

/-- The identity morphism is a left unit for composition. -/
@[simp]
theorem id_comp (f : FanHom Φ Ψ) : (FanHom.id Ψ).comp f = f := ext rfl

variable {N''' V''' : Type*} [AddCommGroup N'''] [AddCommGroup V'''] [Module ℝ V''']
  {i''' : N''' →+ V'''} {Θ : Fan i'''}

/-- Composition of fan morphisms is associative. -/
theorem comp_assoc (h : FanHom Ω Θ) (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) :
    (h.comp g).comp f = h.comp (g.comp f) := ext rfl

end Comp

/-! ### Functoriality of the support -/

/-- A fan morphism carries the support of its source fan into the support of its target fan. -/
theorem mapsTo_support (f : FanHom Φ Ψ) : Set.MapsTo f.realMap Φ.support Ψ.support := by
  intro x hx
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
  obtain ⟨τ, hτ, hστ⟩ := f.map_cone hσ
  exact Ψ.subset_support hτ (hστ ⟨x, hxσ, rfl⟩)

/-! ### The least target cone of a source cone -/

/-- The cones of the target fan which contain the image of a fixed source cone have a least
element. A fan morphism therefore has a well-defined cone-by-cone description: each affine chart
of the source maps to a unique smallest affine chart of the target. -/
theorem exists_isLeast_cone (f : FanHom Φ Ψ) (hσ : σ ∈ Φ.cones) :
    ∃ τ, IsLeast {υ ∈ Ψ.cones | σ.map f.realMap ≤ υ} τ := by
  set T := {υ ∈ Ψ.cones | σ.map f.realMap ≤ υ}
  have hfin : T.Finite := Ψ.finite_cones.subset fun _ hυ ↦ hυ.1
  have hne : T.Nonempty := by
    obtain ⟨τ, hτ, hστ⟩ := f.map_cone hσ
    exact ⟨τ, hτ, hστ⟩
  obtain ⟨τ, hτT, hmin⟩ := hfin.exists_minimal hne
  refine ⟨τ, hτT, fun υ hυ ↦ ?_⟩
  have hinf : τ ⊓ υ ∈ T := ⟨Ψ.inf_mem hτT.1 hυ.1, le_inf hτT.2 hυ.2⟩
  exact le_trans (hmin hinf inf_le_left) inf_le_right

/-- The least cone of the target fan containing the image of a source cone. -/
noncomputable def leastCone (f : FanHom Φ Ψ) (hσ : σ ∈ Φ.cones) : PointedCone ℝ V' :=
  (f.exists_isLeast_cone hσ).choose

/-- `FanHom.leastCone` is the least target cone containing the image of the source cone. -/
theorem isLeast_leastCone (f : FanHom Φ Ψ) (hσ : σ ∈ Φ.cones) :
    IsLeast {υ ∈ Ψ.cones | σ.map f.realMap ≤ υ} (f.leastCone hσ) :=
  (f.exists_isLeast_cone hσ).choose_spec

/-- The least target cone of a source cone is a cone of the target fan. -/
theorem leastCone_mem (f : FanHom Φ Ψ) (hσ : σ ∈ Φ.cones) : f.leastCone hσ ∈ Ψ.cones :=
  (f.isLeast_leastCone hσ).1.1

/-- The least target cone of a source cone contains the image of that cone. -/
theorem map_le_leastCone (f : FanHom Φ Ψ) (hσ : σ ∈ Φ.cones) :
    σ.map f.realMap ≤ f.leastCone hσ :=
  (f.isLeast_leastCone hσ).1.2

/-- The real map of a fan morphism carries a source cone into its least target cone. -/
theorem mapsTo_leastCone (f : FanHom Φ Ψ) (hσ : σ ∈ Φ.cones) :
    Set.MapsTo f.realMap σ (f.leastCone hσ) :=
  fun v hv ↦ f.map_le_leastCone hσ ⟨v, hv, rfl⟩

/-- The least target cone of a source cone lies in every target cone containing its image. -/
theorem leastCone_le (f : FanHom Φ Ψ) (hσ : σ ∈ Φ.cones) {υ : PointedCone ℝ V'}
    (hυ : υ ∈ Ψ.cones) (h : σ.map f.realMap ≤ υ) : f.leastCone hσ ≤ υ :=
  (f.isLeast_leastCone hσ).2 ⟨hυ, h⟩

/-- The least target cone is monotone in the source cone. -/
theorem leastCone_mono (f : FanHom Φ Ψ) {τ σ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones)
    (hσ : σ ∈ Φ.cones) (h : τ ≤ σ) : f.leastCone hτ ≤ f.leastCone hσ :=
  f.leastCone_le hτ (f.leastCone_mem hσ) <|
    (Submodule.map_mono h).trans (f.map_le_leastCone hσ)

/-- The least target cones preserve face inclusions. -/
theorem leastCone_isFaceOf (f : FanHom Φ Ψ) {τ σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (h : τ.IsFaceOf σ) :
    (f.leastCone (Φ.mem_of_isFaceOf hσ h)).IsFaceOf (f.leastCone hσ) :=
  Ψ.isFaceOf_of_le (f.leastCone_mem hσ)
    (f.leastCone_mem (Φ.mem_of_isFaceOf hσ h))
    (f.leastCone_mono (Φ.mem_of_isFaceOf hσ h) hσ h.le)

end FanHom

namespace Fan

variable (Φ : Fan i) (S : Set (PointedCone ℝ V)) (hS : S ⊆ Φ.cones)
  (hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S)

/-- The inclusion of a subfan in its ambient fan, as a fan morphism with identity lattice and
real maps. -/
noncomputable def subfanInclusion : FanHom (Φ.subfan S hS hface) Φ :=
  FanHom.ofLatticeMap (Φ.subfan S hS hface) Φ (AddMonoidHom.id N) fun σ hσ ↦ by
    rw [(Φ.subfan S hS hface).lattice.extend_id, PointedCone.map_id]
    exact ⟨σ, hS (by simpa only [subfan_cones] using hσ), le_rfl⟩

@[simp]
theorem subfanInclusion_latticeMap :
    (Φ.subfanInclusion S hS hface).latticeMap = AddMonoidHom.id N := by
  rw [subfanInclusion, FanHom.ofLatticeMap_latticeMap]

@[simp]
theorem subfanInclusion_realMap :
    (Φ.subfanInclusion S hS hface).realMap = LinearMap.id := by
  rw [subfanInclusion, FanHom.ofLatticeMap_realMap,
    (Φ.subfan S hS hface).lattice.extend_id]

/-- The least ambient cone containing a cone of a subfan is that cone itself. -/
@[simp]
theorem subfanInclusion_leastCone (σ : (Φ.subfan S hS hface).cones) :
    (Φ.subfanInclusion S hS hface).leastCone σ.property = σ.val := by
  apply le_antisymm
  · apply FanHom.leastCone_le _ σ.property (hS (by simpa only [subfan_cones] using σ.property))
    simp [subfanInclusion_realMap]
  · simpa only [subfanInclusion_realMap, PointedCone.map_id] using
      (Φ.subfanInclusion S hS hface).map_le_leastCone σ.property

/-- The inclusion of a fan in itself, as the subfan on all of its cones, is the identity. -/
@[simp]
theorem subfanInclusion_self :
    Φ.subfanInclusion Φ.cones subset_rfl Φ.mem_of_isFaceOf = FanHom.id Φ :=
  FanHom.ext (by simp)

/-- The inclusions of open subfans compose: including a subfan of a subfan in the subfan and then
the subfan in the ambient fan is including it directly in the ambient fan. -/
@[simp]
theorem subfanInclusion_comp_subfanInclusion (T : Set (PointedCone ℝ V))
    (hT : T ⊆ (Φ.subfan S hS hface).cones) (hfaceT : ∀ ⦃σ τ⦄, σ ∈ T → τ.IsFaceOf σ → τ ∈ T) :
    (Φ.subfanInclusion S hS hface).comp ((Φ.subfan S hS hface).subfanInclusion T hT hfaceT) =
      Φ.subfanInclusion T ((hT.trans (Φ.subfan_cones S hS hface).subset).trans hS) hfaceT :=
  FanHom.ext (by simp)

end Fan

end TauCeti.Toric
