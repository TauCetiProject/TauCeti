/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Geometry.Symplectic.JHolomorphic.BranchDegree
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity

/-!
# The quotient of a closed pseudoholomorphic curve by its coincident branches

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C²`,
with the finite preimage `B = u⁻¹(u(Crit u))` of its critical values. The closure `Γ` in `S × S` of
the coincident-branch relation (`TauCeti.coincidentBranchClosure`) is an equivalence relation with
finite classes (`TauCeti.equivalence_coincidentBranchClosure`). In McDuff–Salamon's construction of
the simple curve underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π` through the quotient
map `π : S → S / Γ`, which is a branched cover of degree `d`, the number of coincident branches at a
point off `B`, with local degree `e_z` at `z`, the local multiplicity
`TauCeti.coincidentBranchMultiplicity`.

This file constructs the quotient `S / Γ` (`TauCeti.CoincidentBranchQuotient`), with the quotient
map `π` (`TauCeti.CoincidentBranchQuotient.mk`), and establishes this topological skeleton of the
construction:

* `S / Γ` is a compact connected Hausdorff space
  (`TauCeti.CoincidentBranchQuotient.t2Space`), and two points have the same image under `π`
  exactly when they are related by `Γ` (`TauCeti.CoincidentBranchQuotient.mk_eq_mk_iff`);
* `π` is an open quotient map (`TauCeti.CoincidentBranchQuotient.isOpenQuotientMap_mk`) and a
  closed map with finite fibres;
* every map constant on the classes of `Γ` descends along `π`
  (`TauCeti.CoincidentBranchQuotient.lift`), uniquely
  (`TauCeti.CoincidentBranchQuotient.lift_unique`); in particular `u` descends to a continuous map
  `v : S / Γ → N` with `u = v ∘ π` (`TauCeti.CoincidentBranchQuotient.curve`,
  `TauCeti.CoincidentBranchQuotient.curve_comp_mk`);
* `B` is a union of fibres of `π`, `π` is a local homeomorphism on `S \ B`
  (`TauCeti.CoincidentBranchQuotient.isLocalHomeomorphOn_mk`), and `π` is a covering map over the
  complement of the finite set `π(B)` (`TauCeti.CoincidentBranchQuotient.isCoveringMapOn_mk`)
  whose fibres all have the same number `d ≥ 1` of points
  (`TauCeti.CoincidentBranchQuotient.exists_pos_forall_ncard_preimage_mk_eq`);
* near `z`, the points of `S / Γ` outside `π(B)` near `π z` have exactly `e_z` preimages near `z`
  (`TauCeti.CoincidentBranchQuotient.exists_mem_nhds_forall_eventually_ncard_inter_preimage_mk_eq`),
  so `e_z` is the local degree of `π` at `z`.

Openness of `π` is where the analysis enters: the saturation of an open set `W` is open because
`Γ` propagates to nearby points
(`TauCeti.eventually_exists_germFactorsThrough_of_mem_coincidentBranchClosure`). If `a ∈ W` is
related to `z`, every point near `z` off the finite set `B` has a coincident branch at a point of
`W`. Hausdorffness then follows from openness and the closedness of `Γ`. Near a point
`z ∉ B` the map `u` is immersed, hence injective, and related points have the same image under `u`,
so `π` is injective near `z`.

The holomorphic charts on `S / Γ`, which make it a Riemann surface and `π` holomorphic, are not
constructed here (`TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface`).

## Main definitions

* `TauCeti.CoincidentBranchQuotient`: the quotient `S / Γ` of `S` by the closure `Γ` of the
  coincident-branch relation of `u`.
* `TauCeti.CoincidentBranchQuotient.mk`: the quotient map `π : S → S / Γ`.
* `TauCeti.CoincidentBranchQuotient.lift`: the map on `S / Γ` induced by a map on `S` that is
  constant on the classes of `Γ`.
* `TauCeti.CoincidentBranchQuotient.curve`: the map `v : S / Γ → N` with `u = v ∘ π`.

## Main results

* `TauCeti.CoincidentBranchQuotient.mk_eq_mk_iff`,
  `TauCeti.CoincidentBranchQuotient.mk_eq_mk_iff_of_notMem`: the fibres of `π` are the classes of
  `Γ`, and off `B` the classes of the coincident-branch relation.
* `TauCeti.CoincidentBranchQuotient.isOpenMap_mk`,
  `TauCeti.CoincidentBranchQuotient.isOpenQuotientMap_mk`: `π` is an open quotient map.
* `TauCeti.CoincidentBranchQuotient.t2Space`: `S / Γ` is Hausdorff.
* `TauCeti.CoincidentBranchQuotient.isClosedMap_mk`,
  `TauCeti.CoincidentBranchQuotient.finite_preimage_mk`: `π` is closed with finite fibres.
* `TauCeti.CoincidentBranchQuotient.eventually_forall_ne_mk_of_isClosed`: a closed set
  disjoint from the fibre at `z` stays disjoint from nearby fibres.
* `TauCeti.CoincidentBranchQuotient.continuous_curve`,
  `TauCeti.CoincidentBranchQuotient.curve_comp_mk`: `u` descends to a continuous map on `S / Γ`.
* `TauCeti.CoincidentBranchQuotient.preimage_image_mk_criticalValuePreimage`,
  `TauCeti.CoincidentBranchQuotient.mk_mem_image_criticalValuePreimage_iff`: `B` is saturated.
* `TauCeti.CoincidentBranchQuotient.isLocalHomeomorphOn_mk`: `π` is a local homeomorphism off `B`.
* `TauCeti.CoincidentBranchQuotient.isCoveringMapOn_mk`: `π` is a covering map over the
  complement of `π(B)`.
* `TauCeti.CoincidentBranchQuotient.exists_pos_forall_ncard_preimage_mk_eq`: off `π(B)` the fibres
  of `π` all have `d ≥ 1` points.
* `TauCeti.CoincidentBranchQuotient.exists_mem_nhds_forall_eventually_ncard_inter_preimage_mk_eq`:
  the local degree of `π` at `z` is `e_z`; its `_singleton_mk_eq` form counts the fibres through
  the points `w ∉ B` near `z`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

variable (I u) in
/-- **The quotient `S / Γ` of a Riemann surface by the coincident branches of `u : S → N`**: the
quotient of `S` by the closure `Γ` in `S × S` of the coincident-branch relation of `u`
(`TauCeti.coincidentBranchClosure`), with the quotient topology. For a nonconstant `C²`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold, `Γ` is an equivalence relation, `S / Γ` is a compact connected Hausdorff space
(`TauCeti.CoincidentBranchQuotient.t2Space`), and `u` factors through it
(`TauCeti.CoincidentBranchQuotient.curve_comp_mk`). -/
def CoincidentBranchQuotient : Type _ :=
  Quot fun z ζ : S ↦ (z, ζ) ∈ coincidentBranchClosure I u

namespace CoincidentBranchQuotient

@[no_expose] instance : TopologicalSpace (CoincidentBranchQuotient I u) :=
  inferInstanceAs (TopologicalSpace (Quot _))

variable (I u) in
/-- **The quotient map** `π : S → S / Γ` onto the quotient by the closure `Γ` of the
coincident-branch relation of `u`. -/
def mk : S → CoincidentBranchQuotient I u :=
  Quot.mk _

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- Points related by the closure `Γ` of the coincident-branch relation have the same image in
`S / Γ`. -/
theorem mk_eq_mk_of_mem_coincidentBranchClosure {z ζ : S}
    (h : (z, ζ) ∈ coincidentBranchClosure I u) : mk I u z = mk I u ζ :=
  Quot.sound h

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem continuous_mk : Continuous (mk I u) :=
  continuous_quot_mk

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem mk_surjective : Function.Surjective (mk I u) :=
  Quot.mk_surjective

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem isQuotientMap_mk : IsQuotientMap (mk I u) :=
  isQuotientMap_quot_mk

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- **Induction on `S / Γ`**: a property of the points of `S / Γ` holds for all of them once it
holds for the image under `π` of every point of `S`. -/
@[elab_as_elim]
theorem ind {p : CoincidentBranchQuotient I u → Prop} (h : ∀ z, p (mk I u z))
    (q : CoincidentBranchQuotient I u) : p q :=
  Quot.ind h q

instance [CompactSpace S] : CompactSpace (CoincidentBranchQuotient I u) :=
  inferInstanceAs (CompactSpace (Quot _))

instance [PreconnectedSpace S] : PreconnectedSpace (CoincidentBranchQuotient I u) :=
  ⟨(mk_surjective (I := I) (u := u)).range_eq ▸ isPreconnected_range continuous_mk⟩

instance [ConnectedSpace S] : ConnectedSpace (CoincidentBranchQuotient I u) :=
  mk_surjective.connectedSpace continuous_mk

/-- **The fibres of `π` are the classes of `Γ`.** For a nonconstant `C²` pseudoholomorphic map `u`
from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold, two
points have the same image in `S / Γ` exactly when they are related by the closure `Γ` of the
coincident-branch relation. -/
theorem mk_eq_mk_iff [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z ζ : S} :
    mk I u z = mk I u ζ ↔ (z, ζ) ∈ coincidentBranchClosure I u :=
  Quot.eq.trans (equivalence_coincidentBranchClosure hu hJu hne).eqvGen_iff

/-- **Off the critical values, the fibres of `π` are the classes of the coincident-branch
relation.** For a nonconstant `C²` pseudoholomorphic map `u` from a compact connected Hausdorff
Riemann surface into a Hausdorff almost complex manifold and a point `z` outside
`B = u⁻¹(u(Crit u))`, a point `ζ` has the image of `z` in `S / Γ` exactly when the branch of `u`
at `z` factors holomorphically through the branch of `u` at `ζ`. -/
theorem mk_eq_mk_iff_of_notMem [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z ζ : S} (hz : z ∉ criticalValuePreimage I u) :
    mk I u z = mk I u ζ ↔ GermFactorsThrough u z u ζ :=
  (mk_eq_mk_iff hu hJu hne).trans (mem_coincidentBranchClosure_iff_of_notMem hu hJu hz)

/-- **Off the critical values, the fibre of `π` is the set of coincident branches.** For a
nonconstant `C²` pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold and a point `z` outside `B = u⁻¹(u(Crit u))`, the fibre of `π`
through `z` consists of the points `ζ` such that the branch of `u` at `z` factors holomorphically
through the branch of `u` at `ζ`. -/
theorem preimage_mk_singleton_mk_of_notMem [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S}
    (hz : z ∉ criticalValuePreimage I u) :
    mk I u ⁻¹' {mk I u z} = {ζ | GermFactorsThrough u z u ζ} :=
  ext fun _ ↦ eq_comm.trans (mk_eq_mk_iff_of_notMem hu hJu hne hz)

/-! ### The induced map on the quotient -/

section lift

variable {X : Type*}

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- **The universal property of `S / Γ`**: a map `f` on `S` taking the same value at points related
by the closure `Γ` of the coincident-branch relation of `u` descends to a map on `S / Γ` with
`f = lift f hf ∘ π` (`TauCeti.CoincidentBranchQuotient.lift_comp_mk`). -/
def lift (f : S → X) (hf : ∀ z ζ, (z, ζ) ∈ coincidentBranchClosure I u → f z = f ζ) :
    CoincidentBranchQuotient I u → X :=
  Quot.lift f hf

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
@[simp]
theorem lift_mk (f : S → X) (hf : ∀ z ζ, (z, ζ) ∈ coincidentBranchClosure I u → f z = f ζ)
    (z : S) : lift f hf (mk I u z) = f z :=
  (rfl)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- A map constant on the classes of `Γ` factors through `S / Γ`: `f = lift f hf ∘ π`. -/
theorem lift_comp_mk (f : S → X)
    (hf : ∀ z ζ, (z, ζ) ∈ coincidentBranchClosure I u → f z = f ζ) : lift f hf ∘ mk I u = f :=
  (rfl)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The map on `S / Γ` induced by `f` is the only map `g` with `g ∘ π = f`. -/
theorem lift_unique (f : S → X) (hf : ∀ z ζ, (z, ζ) ∈ coincidentBranchClosure I u → f z = f ζ)
    {g : CoincidentBranchQuotient I u → X} (hg : g ∘ mk I u = f) : g = lift f hf :=
  mk_surjective.injective_comp_right (hg.trans (lift_comp_mk f hf).symm)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The map on `S / Γ` induced by a continuous map is continuous. -/
theorem continuous_lift [TopologicalSpace X] {f : S → X}
    (hf : ∀ z ζ, (z, ζ) ∈ coincidentBranchClosure I u → f z = f ζ) (hfc : Continuous f) :
    Continuous (lift f hf) :=
  continuous_quot_lift _ hfc

end lift

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
variable (I) in
/-- **The map `v : S / Γ → N` induced by `u`**, for a continuous map `u` into a Hausdorff space:
`u` takes the same value at points related by the closure `Γ` of its coincident-branch relation,
so it factors as `u = v ∘ π` (`TauCeti.CoincidentBranchQuotient.curve_comp_mk`). -/
def curve [T2Space N] (hu : Continuous u) : CoincidentBranchQuotient I u → N :=
  lift u fun _ _ h ↦ apply_eq_of_mem_coincidentBranchClosure hu h

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
@[simp]
theorem curve_mk [T2Space N] (hu : Continuous u) (z : S) : curve I hu (mk I u z) = u z :=
  (rfl)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- **`u` factors through `S / Γ`**: `u = v ∘ π`. -/
theorem curve_comp_mk [T2Space N] (hu : Continuous u) : curve I hu ∘ mk I u = u :=
  (rfl)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The map `v : S / Γ → N` induced by `u` is continuous. -/
theorem continuous_curve [T2Space N] (hu : Continuous u) : Continuous (curve I hu) :=
  continuous_lift _ hu

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- Points with the same image in `S / Γ` have the same image under a continuous map `u` into a
Hausdorff space. -/
theorem apply_eq_of_mk_eq [T2Space N] (hu : Continuous u) {z ζ : S}
    (h : mk I u z = mk I u ζ) : u z = u ζ :=
  congrArg (curve I hu) h

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- If a continuous map `u` into a Hausdorff space takes two distinct values, so does the quotient
map `π : S → S / Γ`. -/
theorem exists_mk_ne_mk [T2Space N] (hu : Continuous u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ x₁ x₂, mk I u x₁ ≠ mk I u x₂ :=
  let ⟨x₁, x₂, h⟩ := hne
  ⟨x₁, x₂, fun h' ↦ h (apply_eq_of_mk_eq hu h')⟩

/-- **The fibres of `π` are finite**, for a nonconstant `C¹` pseudoholomorphic map from a compact
connected Riemann surface into a Hausdorff almost complex manifold: they lie in the fibres of
`u`. -/
theorem finite_preimage_mk [CompactSpace S] [PreconnectedSpace S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (q : CoincidentBranchQuotient I u) :
    (mk I u ⁻¹' {q}).Finite := by
  obtain ⟨z, rfl⟩ := mk_surjective q
  exact (finite_preimage_singleton_of_isPseudoholomorphic hu hJu hne (u z)).subset fun _ hζ ↦
    apply_eq_of_mk_eq hu.continuous hζ

/-! ### Openness and separation -/

/-- **The quotient map `π : S → S / Γ` is open**, for a nonconstant `C²` pseudoholomorphic map `u`
from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold. -/
theorem isOpenMap_mk [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : IsOpenMap (mk I u) := by
  intro W hW
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_iff_mem_nhds]
  rintro z ⟨a, ha, haz⟩
  -- If `a ∈ W` is related to `z` by `Γ`, then every point near `z` outside the finite set `B` has
  -- a coincident branch at a point of `W`, so the saturation of `W` is a neighbourhood of `z`.
  -- The points near `z` other than `z` lie outside the finite set `B`.
  have hB := eventually_ne_imp_notMem_criticalValuePreimage (hu.of_le one_le_two) hJu hne z
  filter_upwards [hB, eventually_exists_germFactorsThrough_of_mem_coincidentBranchClosure hu hJu
    hne ((mk_eq_mk_iff hu hJu hne).1 haz) (hW.mem_nhds ha)] with y hyB hy
  by_cases hyz : y = z
  · exact hyz ▸ ⟨a, ha, haz⟩
  obtain ⟨ζ, hζ, hyζ⟩ := hy (hyB hyz)
  exact ⟨ζ, hζ, (mk_eq_mk_of_mem_coincidentBranchClosure
    (mem_coincidentBranchClosure_of_germFactorsThrough (hyB hyz) hyζ)).symm⟩

/-- **The quotient map `π : S → S / Γ` is an open quotient map**, for a nonconstant `C²`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold. -/
theorem isOpenQuotientMap_mk [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : IsOpenQuotientMap (mk I u) :=
  ⟨mk_surjective, continuous_mk, isOpenMap_mk hu hJu hne⟩

/-- **The quotient `S / Γ` is Hausdorff**, for a nonconstant `C²` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold: the quotient
map is open and the relation `Γ` is closed. -/
theorem t2Space [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : T2Space (CoincidentBranchQuotient I u) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk hu hJu hne)]
  convert isClosed_coincidentBranchClosure (I := I) (u := u) using 1
  ext p
  exact mk_eq_mk_iff hu hJu hne

/-- **The quotient map `π : S → S / Γ` is closed**, for a nonconstant `C²` pseudoholomorphic map
from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold, being
a continuous map from a compact space to a Hausdorff space. -/
theorem isClosedMap_mk [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : IsClosedMap (mk I u) :=
  have := t2Space hu hJu hne
  continuous_mk.isClosedMap

/-- If a closed set misses the quotient fibre through `z`, it misses the quotient fibres
through all points sufficiently close to `z`. -/
theorem eventually_forall_ne_mk_of_isClosed
    [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {C : Set S} (hC : IsClosed C) {z : S}
    (hz : ∀ y ∈ C, mk I u y ≠ mk I u z) :
    ∀ᶠ w in 𝓝 z, ∀ y ∈ C, mk I u y ≠ mk I u w := by
  have h := (isClosedMap_mk hu hJu hne).eventually_nhds_fiber
    (p := fun y ↦ y ∉ C) (mk I u z) fun y hy ↦
      hC.compl_mem_nhds (fun hyC ↦ hz y hyC hy)
  filter_upwards [continuous_mk.continuousAt.eventually h] with w hw y hy heq
  exact hw y heq hy

/-! ### The covering off the critical values -/

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- **The preimage of the critical values is a union of fibres of `π`**, for a continuous map `u`
into a Hausdorff space: related points have the same image under `u`. -/
theorem preimage_image_mk_criticalValuePreimage [T2Space N] (hu : Continuous u) :
    mk I u ⁻¹' (mk I u '' criticalValuePreimage I u) = criticalValuePreimage I u := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro z ⟨b, hb, hbz⟩
  exact (mem_criticalValuePreimage_iff_of_apply_eq (apply_eq_of_mk_eq hu hbz)).1 hb

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- **A point lies over the image of the critical values exactly when it is in `B`**, for a
continuous map `u` into a Hausdorff space: `B = u⁻¹(u(Crit u))` is a union of fibres of `π`. -/
theorem mk_mem_image_criticalValuePreimage_iff [T2Space N] (hu : Continuous u) {z : S} :
    mk I u z ∈ mk I u '' criticalValuePreimage I u ↔ z ∈ criticalValuePreimage I u := by
  rw [← mem_preimage, preimage_image_mk_criticalValuePreimage hu]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **`π` is injective near a point off the critical values.** For a `C¹` pseudoholomorphic map
`u` into a Hausdorff almost complex manifold and a point `z ∉ u⁻¹(u(Crit u))`, the map `u` is
immersed, hence injective, near `z`, and points with the same image in `S / Γ` have the same image
under `u`. -/
theorem exists_mem_nhds_injOn_mk [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z : S}
    (hz : z ∉ criticalValuePreimage I u) : ∃ t ∈ 𝓝 z, InjOn (mk I u) t := by
  obtain ⟨t, ht, htinj⟩ := (hu z).exists_mem_nhds_injOn one_ne_zero
    ((hJu.isPseudoholomorphicAt z).injective_mfderiv_iff_ne_zero.2
      (mfderiv_ne_zero_of_notMem_criticalValuePreimage hz))
  exact ⟨t, ht, fun _ hy _ hy' h ↦ htinj hy hy' (apply_eq_of_mk_eq hu.continuous h)⟩

/-- **`π` is a local homeomorphism off the critical values.** For a nonconstant `C²`
pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface into a Hausdorff
almost complex manifold, the quotient map `π : S → S / Γ` restricts to a homeomorphism onto an open
set near every point outside `B = u⁻¹(u(Crit u))`: it is continuous, open, and injective near such
points. -/
theorem isLocalHomeomorphOn_mk [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : IsLocalHomeomorphOn (mk I u) (criticalValuePreimage I u)ᶜ := by
  refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun z hz ↦ ?_
  obtain ⟨t, ht, htinj⟩ := exists_mem_nhds_injOn_mk (hu.of_le one_le_two) hJu hz
  refine ⟨interior t, interior_mem_nhds.2 ht, .of_continuous_injective_isOpenMap
    (continuous_mk.comp continuous_subtypeVal) (fun y y' h ↦ Subtype.ext ?_)
    ((isOpenMap_mk hu hJu hne).domRestrict isOpen_interior)⟩
  exact htinj (interior_subset y.property) (interior_subset y'.property) h

/-- **`π` is a covering map off the critical values.** For a nonconstant `C²` pseudoholomorphic map
`u` from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold, the
quotient map `π : S → S / Γ` is a covering map over the complement of the image of the finite set
`B = u⁻¹(u(Crit u))`: it is a closed map with finite fibres, and a local homeomorphism on
`π⁻¹(π(B)ᶜ) = S \ B`. -/
theorem isCoveringMapOn_mk [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsCoveringMapOn (mk I u) (mk I u '' criticalValuePreimage I u)ᶜ := by
  refine (isClosedMap_mk hu hJu hne).isCoveringMapOn_of_isLocalHomeomorphOn
    (fun q _ ↦ finite_preimage_mk (hu.of_le one_le_two) hJu hne q) ?_
  rw [preimage_compl, preimage_image_mk_criticalValuePreimage hu.continuous]
  exact isLocalHomeomorphOn_mk hu hJu hne

/-- **The degree of `π`.** For a nonconstant `C²` pseudoholomorphic map `u` from a compact connected
Hausdorff Riemann surface into a Hausdorff almost complex manifold, there is a `d ≥ 1` such that
every point of `S / Γ` outside the image of `B = u⁻¹(u(Crit u))` has exactly `d` preimages under
`π`: the number of coincident branches of `u` at a point off `B`. -/
theorem exists_pos_forall_ncard_preimage_mk_eq [CompactSpace S] [ConnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ d : ℕ, 0 < d ∧ ∀ q ∉ mk I u '' criticalValuePreimage I u, (mk I u ⁻¹' {q}).ncard = d := by
  obtain ⟨d, hd, h⟩ := exists_pos_forall_ncard_setOf_germFactorsThrough_eq hu hJu hne
  refine ⟨d, hd, fun q hq ↦ ?_⟩
  obtain ⟨z, rfl⟩ := mk_surjective q
  have hz : z ∉ criticalValuePreimage I u := fun h ↦ hq (mem_image_of_mem _ h)
  rw [preimage_mk_singleton_mk_of_notMem hu hJu hne hz, h z hz]

/-- **The fibres of `π` near `z`, counted near `z`.** Let `u` be a nonconstant `C²`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold. Every point `z` has a neighbourhood `V` such that for every neighbourhood
`V' ⊆ V` of `z`, the fibre of `π` through every point `w ∉ B = u⁻¹(u(Crit u))` near `z` meets `V'`
in exactly `e_z` points, where `e_z` is the local multiplicity
`TauCeti.coincidentBranchMultiplicity` of the coincident-branch relation at `z`. -/
theorem exists_mem_nhds_forall_eventually_ncard_inter_preimage_singleton_mk_eq [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    ∃ V ∈ 𝓝 z, ∀ V' ∈ 𝓝 z, V' ⊆ V → ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
      (V' ∩ mk I u ⁻¹' {mk I u w}).ncard = coincidentBranchMultiplicity I u z := by
  obtain ⟨V, hV, h⟩ :=
    exists_mem_nhds_forall_eventually_ncard_eq_coincidentBranchMultiplicity hu hJu hne z
  refine ⟨V, hV, fun V' hV' hV'V ↦ ?_⟩
  filter_upwards [h V' hV' hV'V] with w hw hwB
  rw [preimage_mk_singleton_mk_of_notMem hu hJu hne hwB, hw hwB]

/-- **The local degree of `π` is the local multiplicity.** Let `u` be a nonconstant `C²`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold. Every point `z` has a neighbourhood `V` such that for every neighbourhood
`V' ⊆ V` of `z`, every point of `S / Γ` near `π z` outside the image of `B = u⁻¹(u(Crit u))` has
exactly `e_z` preimages under `π` in `V'`, where `e_z` is the local multiplicity
`TauCeti.coincidentBranchMultiplicity` of the coincident-branch relation at `z`. -/
theorem exists_mem_nhds_forall_eventually_ncard_inter_preimage_mk_eq [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    ∃ V ∈ 𝓝 z, ∀ V' ∈ 𝓝 z, V' ⊆ V → ∀ᶠ q in 𝓝 (mk I u z),
      q ∉ mk I u '' criticalValuePreimage I u →
        (V' ∩ mk I u ⁻¹' {q}).ncard = coincidentBranchMultiplicity I u z := by
  obtain ⟨V, hV, h⟩ := exists_mem_nhds_forall_eventually_ncard_inter_preimage_singleton_mk_eq
    hu hJu hne z
  refine ⟨V, hV, fun V' hV' hV'V ↦ ?_⟩
  -- Since `π` is open, the points near `π z` are images of points near `z`.
  filter_upwards [(isOpenMap_mk hu hJu hne).image_mem_nhds (h V' hV' hV'V)]
  rintro _ ⟨w, hw, rfl⟩ hwB
  exact hw fun h ↦ hwB (mem_image_of_mem _ h)

end CoincidentBranchQuotient

end TauCeti
