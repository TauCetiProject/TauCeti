/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Topology.JordanCurve.Basic
public import TauCeti.Topology.Order.Interval.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Rotational invariant curves of annulus maps

For a self-map `f` of an annulus `AddCircle ℓ × Y`, where `Y` is a topological space (in the
applications an interval of `ℝ`), a *rotational invariant curve* is a set `C` with `f '' C = C`
that is a Jordan curve (`TauCeti.IsJordanCurve`) with a parametrization
`TauCeti.jordanParam e : Circle → AddCircle ℓ × Y` which is not null-homotopic
(`TauCeti.IsRotationalInvariantCurve`). Non-null-homotopy excludes the invariant curves bounding
a disc in the annulus, such as a small circle around a fixed point. For a genuine
annulus, with `ℓ ≠ 0` and `Y` a nonempty interval of `ℝ`, the second factor is contractible, so a
loop that is not null-homotopic winds around the circle factor; for an arbitrary `Y` the
nontrivial homotopy class may come from `Y` instead. This is the notion of Birkhoff's theorem on
invariant curves of twist maps, and of the rotational caustics of convex billiards
(Bialy–Mironov).

The definition asks only `f '' C = C` of an arbitrary self-map `f`. We record:

* the parametrization `TauCeti.jordanParam e` is not null-homotopic for *every* homeomorphism
  `e : C ≃ₜ Circle` (`TauCeti.IsRotationalInvariantCurve.not_nullhomotopic`);
* an invariant set that is the range of an embedding `c : C(Circle, AddCircle ℓ × Y)` that is not
  null-homotopic is a rotational invariant curve
  (`TauCeti.IsRotationalInvariantCurve.of_isEmbedding`); when `Y` is Hausdorff, it is enough that
  `c` is injective, and every rotational invariant curve is of this form
  (`TauCeti.IsRotationalInvariantCurve.of_injective`, `TauCeti.isRotationalInvariantCurve_iff`);
* the graph `{y = ψ(x)}` of a continuous function `ψ`, and in particular a horizontal circle
  `{y = c}`, is a rotational invariant curve of every map that sends it onto itself
  (`TauCeti.isRotationalInvariantCurve_graph`, `TauCeti.isRotationalInvariantCurve_horizontal`);
* conjugating `f` by a homeomorphism `e` of the annulus carries rotational invariant curves of `f`
  to rotational invariant curves of `e ∘ f ∘ e⁻¹`
  (`TauCeti.IsRotationalInvariantCurve.image_homeomorph`, with the iff form
  `TauCeti.isRotationalInvariantCurve_image_homeomorph_iff`); for instance a fibre reflection
  `I`, an involution, carries rotational invariant curves of `f` to those of `I ∘ f ∘ I`;
* for a contractible fibre `Y`, a rotational invariant curve stays one when the fibre is enlarged,
  for example from the open annulus to the closed one
  (`TauCeti.IsRotationalInvariantCurve.image_prodMap`);
* conversely, a set that an embedding of annuli carries to a rotational invariant curve is one
  itself, for a map that the embedding intertwines on this set
  (`TauCeti.IsRotationalInvariantCurve.of_image`);
* a rotational invariant curve is a Jordan curve
  (`TauCeti.IsRotationalInvariantCurve.isJordanCurve`), hence nonempty and compact, so if it lies
  in an open band `a < φ y < b`, for `φ : Y → ℝ` with `φ ∘ Prod.snd` continuous on the curve, it
  lies in a closed band `a' ≤ φ y ≤ b'` with `a < a' ≤ b' < b`
  (`TauCeti.IsRotationalInvariantCurve.exists_subset_Icc`, from `IsCompact.exists_Icc_between`).

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric
  billiard tables*, Ann. of Math. 196 (2022), Theorem 1.1.
-/

public section

open Set Topology

namespace TauCeti

variable {ℓ : ℝ} {Y : Type*} [TopologicalSpace Y]

/-- A rotational invariant curve of a self-map `f` of the annulus `AddCircle ℓ × Y`: a set `C`
with `f '' C = C` that is a Jordan curve with a parametrization by the circle which is not
null-homotopic (Bialy–Mironov, Theorem 1.1). -/
structure IsRotationalInvariantCurve (f : AddCircle ℓ × Y → AddCircle ℓ × Y)
    (C : Set (AddCircle ℓ × Y)) : Prop where
  /-- The curve is invariant: `f '' C = C`. -/
  image_eq : f '' C = C
  /-- The curve is a Jordan curve whose parametrization `TauCeti.jordanParam e` by the circle is
  not null-homotopic. -/
  exists_not_nullhomotopic : ∃ e : C ≃ₜ Circle,
    ¬ (⟨jordanParam e, continuous_jordanParam e⟩ : C(Circle, AddCircle ℓ × Y)).Nullhomotopic

variable {f : AddCircle ℓ × Y → AddCircle ℓ × Y} {C : Set (AddCircle ℓ × Y)}

namespace IsRotationalInvariantCurve

/-- A rotational invariant curve is a Jordan curve. -/
theorem isJordanCurve (hC : IsRotationalInvariantCurve f C) : IsJordanCurve C :=
  let ⟨e, _⟩ := hC.exists_not_nullhomotopic
  isJordanCurve_iff.2 ⟨e⟩

/-- The parametrization `TauCeti.jordanParam e` of a rotational invariant curve is not
null-homotopic for every homeomorphism `e : C ≃ₜ Circle`, not only for the one supplied by the
definition: two parametrizations differ by a homeomorphism of the circle. -/
theorem not_nullhomotopic (hC : IsRotationalInvariantCurve f C) (e : C ≃ₜ Circle) :
    ¬ (⟨jordanParam e, continuous_jordanParam e⟩ : C(Circle, AddCircle ℓ × Y)).Nullhomotopic := by
  obtain ⟨g, hg⟩ := hC.exists_not_nullhomotopic
  intro h
  refine hg ?_
  convert h.comp_left (g.symm.trans e).toContinuousMap using 1
  ext1 u
  simp

/-- An invariant set `C` that is the range of an embedding `c : C(Circle, AddCircle ℓ × Y)` which
is not null-homotopic is a rotational invariant curve. -/
theorem of_isEmbedding (hf : f '' C = C) (c : C(Circle, AddCircle ℓ × Y))
    (hc : IsEmbedding c) (hcr : range c = C) (hnc : ¬ c.Nullhomotopic) :
    IsRotationalInvariantCurve f C := by
  subst hcr
  refine ⟨hf, hc.toHomeomorph.symm, ?_⟩
  convert hnc using 2
  ext1 u
  simp

/-- An invariant set `C` that is the range of an injective continuous map
`c : C(Circle, AddCircle ℓ × Y)` which is not null-homotopic is a rotational invariant curve. The
fibre `Y` is Hausdorff, so that `c` is a homeomorphism onto `C`. -/
theorem of_injective [T2Space Y] (hf : f '' C = C) (c : C(Circle, AddCircle ℓ × Y))
    (hc : Function.Injective c) (hcr : range c = C) (hnc : ¬ c.Nullhomotopic) :
    IsRotationalInvariantCurve f C :=
  .of_isEmbedding hf c (c.continuous.isClosedEmbedding hc).isEmbedding hcr hnc

/-- **Restricting a rotational invariant curve to a smaller annulus.** Let `φ` be an embedding of
annuli that carries `C` to a rotational invariant curve of `g` and intertwines `f` with `g` on `C`.
Then `C` is a rotational invariant curve of `f`. -/
theorem of_image {ℓ' : ℝ} {Z : Type*} [TopologicalSpace Z]
    {g : AddCircle ℓ' × Z → AddCircle ℓ' × Z} {φ : AddCircle ℓ × Y → AddCircle ℓ' × Z}
    (hφ : IsEmbedding φ) (h : ∀ z ∈ C, φ (f z) = g (φ z))
    (hC : IsRotationalInvariantCurve g (φ '' C)) : IsRotationalInvariantCurve f C := by
  obtain ⟨e, he⟩ := hC.exists_not_nullhomotopic
  refine ⟨hφ.injective.image_injective ?_, (hφ.homeomorphImage C).trans e, fun hnull ↦ he ?_⟩
  · rw [← image_comp, ← hC.image_eq, ← image_comp]
    exact image_congr h
  · convert hnull.comp_right ⟨φ, hφ.continuous⟩ using 1
    ext1 u
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, jordanParam_apply,
      Homeomorph.symm_trans_apply]
    exact (congrArg Subtype.val ((hφ.homeomorphImage C).apply_symm_apply (e.symm u))).symm

/-- Conjugating by a homeomorphism `e` of the annulus carries a rotational invariant curve `C` of
`f` to the rotational invariant curve `e '' C` of `e ∘ f ∘ e⁻¹`. -/
theorem image_homeomorph (hC : IsRotationalInvariantCurve f C)
    (e : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y) :
    IsRotationalInvariantCurve (e ∘ f ∘ e.symm) (e '' C) :=
  .of_image (g := f) e.symm.isEmbedding (fun z _ ↦ by simp) (by simpa [image_image] using hC)

/-- **Rotational invariant curves under enlarging the fibre.** Let `i : Y → Z` be continuous and
injective, with `Y` contractible, and suppose that `id × i` semiconjugates a self-map `f` of
`AddCircle ℓ × Y` to a self-map `g` of `AddCircle ℓ × Z`. Then the image under `id × i` of a
rotational invariant curve of `f` is a rotational invariant curve of `g`. An example is the
inclusion of the open annulus in the closed one. -/
theorem image_prodMap [ContractibleSpace Y] {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g : AddCircle ℓ × Z → AddCircle ℓ × Z} {i : Y → Z} (hC : IsRotationalInvariantCurve f C)
    (hi : Continuous i) (hinj : Function.Injective i)
    (h : Function.Semiconj (Prod.map id i) f g) :
    IsRotationalInvariantCurve g (Prod.map id i '' C) := by
  obtain ⟨e, he⟩ := hC.exists_not_nullhomotopic
  let c : C(Circle, AddCircle ℓ × Y) := ⟨jordanParam e, continuous_jordanParam e⟩
  let φ : C(AddCircle ℓ × Y, AddCircle ℓ × Z) := ⟨Prod.map id i, by fun_prop⟩
  refine .of_injective ?_ (φ.comp c)
    ((Function.injective_id.prodMap hinj).comp (jordanParam_injective e)) ?_ fun hnull ↦ he ?_
  · rw [← image_comp, ← h.comp_eq, image_comp, hC.image_eq]
  · rw [ContinuousMap.coe_comp, range_comp]
    exact congrArg _ (range_jordanParam e)
  -- The first coordinate is null-homotopic, and the second one because `Y` is contractible.
  · obtain ⟨θ, ⟨hθ⟩⟩ := hnull.comp_right (⟨Prod.fst, continuous_fst⟩ : C(AddCircle ℓ × Z, _))
    obtain ⟨y, ⟨hy⟩⟩ :=
      ((contractible_iff_id_nullhomotopic Y).1 inferInstance).comp_left
        ((⟨Prod.snd, continuous_snd⟩ : C(AddCircle ℓ × Y, Y)).comp c)
    exact ⟨(θ, y), ⟨hθ.prodMk hy⟩⟩

/-- A rotational invariant curve is nonempty. -/
theorem nonempty (hC : IsRotationalInvariantCurve f C) : C.Nonempty :=
  hC.isJordanCurve.nonempty

/-- A rotational invariant curve is compact. -/
theorem isCompact (hC : IsRotationalInvariantCurve f C) : IsCompact C :=
  hC.isJordanCurve.isCompact

/-- A rotational invariant curve in an open band `a < φ y < b`, for a function `φ : Y → ℝ` such
that `φ ∘ Prod.snd` is continuous on the curve, lies in a closed band `a' ≤ φ y ≤ b'` with
`a < a' ≤ b' < b`. -/
theorem exists_subset_Icc (hC : IsRotationalInvariantCurve f C) {φ : Y → ℝ}
    (hφ : ContinuousOn (fun x : AddCircle ℓ × Y => φ x.2) C) {a b : ℝ}
    (hCab : ∀ x ∈ C, φ x.2 ∈ Ioo a b) :
    ∃ a' b', a < a' ∧ a' ≤ b' ∧ b' < b ∧ ∀ x ∈ C, φ x.2 ∈ Icc a' b' := by
  obtain ⟨c, d, hK, hcd⟩ := (hC.isCompact.image_of_continuousOn hφ).exists_Icc_between
    (hC.nonempty.image _) (image_subset_iff.2 hCab)
  obtain ⟨x, hx⟩ := hC.nonempty
  have hlt : c < d := (hK ⟨x, hx, rfl⟩).1.trans (hK ⟨x, hx, rfl⟩).2
  exact ⟨c, d, (hcd ⟨le_rfl, hlt.le⟩).1, hlt.le, (hcd ⟨hlt.le, le_rfl⟩).2,
    fun y hy => Ioo_subset_Icc_self (hK ⟨y, hy, rfl⟩)⟩

end IsRotationalInvariantCurve

/-- For a Hausdorff fibre `Y`, a rotational invariant curve of `f` is an invariant set that is the
range of an injective continuous map `c : C(Circle, AddCircle ℓ × Y)` which is not
null-homotopic. -/
theorem isRotationalInvariantCurve_iff [T2Space Y] :
    IsRotationalInvariantCurve f C ↔ f '' C = C ∧ ∃ c : C(Circle, AddCircle ℓ × Y),
      Function.Injective c ∧ range c = C ∧ ¬ c.Nullhomotopic := by
  refine ⟨fun hC => ?_, fun ⟨hf, c, hc, hcr, hnc⟩ => .of_injective hf c hc hcr hnc⟩
  obtain ⟨e, he⟩ := hC.exists_not_nullhomotopic
  exact ⟨hC.image_eq, _, jordanParam_injective e, range_jordanParam e, he⟩

/-- The graph of a continuous function that is mapped onto itself is a rotational invariant
curve. -/
theorem isRotationalInvariantCurve_graph {ψ : AddCircle ℓ → Y} (hℓ : ℓ ≠ 0)
    (hψ : Continuous ψ) (hf : f '' {z | z.2 = ψ z.1} = {z | z.2 = ψ z.1}) :
    IsRotationalInvariantCurve f {z : AddCircle ℓ × Y | z.2 = ψ z.1} := by
  let e := (AddCircle.homeomorphCircle hℓ).symm
  refine .of_isEmbedding hf ⟨fun u ↦ (e u, ψ (e u)), by fun_prop⟩
    ((isEmbedding_graph hψ).comp e.isEmbedding) ?_ fun h ↦ ?_
  · ext z
    refine ⟨by rintro ⟨u, rfl⟩; rfl, fun hz ↦ ⟨e.symm z.1, Prod.ext (e.apply_symm_apply _) ?_⟩⟩
    exact (congrArg ψ (e.apply_symm_apply _)).trans (Eq.symm hz)
  · -- composing with the projection to the circle factor would make the circle contractible
    refine Circle.not_contractibleSpace ((contractible_iff_id_nullhomotopic _).2 ?_)
    convert h.comp_right (⟨fun z ↦ e.symm z.1, by fun_prop⟩ : C(AddCircle ℓ × Y, Circle)) using 1
    ext1 u
    exact (e.symm_apply_apply u).symm

/-- A horizontal circle that is mapped onto itself is a rotational invariant curve. -/
theorem isRotationalInvariantCurve_horizontal {c : Y} (hℓ : ℓ ≠ 0)
    (hf : f '' {z | z.2 = c} = {z | z.2 = c}) :
    IsRotationalInvariantCurve f {z : AddCircle ℓ × Y | z.2 = c} :=
  isRotationalInvariantCurve_graph (ψ := fun _ ↦ c) hℓ continuous_const hf

/-- For a homeomorphism `e` of the annulus, `e '' C` is a rotational invariant curve of
`e ∘ f ∘ e⁻¹` if and only if `C` is a rotational invariant curve of `f`. -/
@[simp]
theorem isRotationalInvariantCurve_image_homeomorph_iff (e : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y) :
    IsRotationalInvariantCurve (e ∘ f ∘ e.symm) (e '' C) ↔ IsRotationalInvariantCurve f C := by
  refine ⟨fun h => ?_, fun h => h.image_homeomorph e⟩
  simpa [Function.comp_def, image_image] using h.image_homeomorph e.symm

end TauCeti
