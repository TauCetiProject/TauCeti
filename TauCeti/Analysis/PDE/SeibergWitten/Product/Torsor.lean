/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Twist
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Pullback

/-!
# The torsor of `Spinᶜ` structures on `(ℝ / pℤ) × Y` with pulled-back first Chern class

Let `Y` be a compact manifold, `X = (ℝ / pℤ) × Y` and `pr₂ : X → Y` the projection. The isomorphism
classes of `Spinᶜ` structures on `X` with a given orientation form a torsor under `H²(X; ℤ)`
(`TauCeti.SpinCStructure.isoClassAddTorsor`). This file identifies the structures whose first Chern
class is pulled back from `Y`: they are the ones pulled back from `Y`, and they form a torsor under
`H²(Y; ℤ)`.

The input is the integral pullback of twists: if `c₁(s)` is pulled back from `Y`, then
`c₁(s ⊗ L) = c₁(s) + 2 c₁(L)` is pulled back exactly when the class of `L` is, since `H¹(Y; ℤ)` is
torsion-free
(`TauCeti.SpinCStructure.firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`). So the
class of `L` itself, and not only its double, descends to `Y`, and two-torsion is not lost.

These are the `Spinᶜ` structures which can carry solutions of the Seiberg-Witten equations on
`X` whose curvature has no circle component. The descent of such solutions to `Y` starts from the
`Spinᶜ` structure on `Y` found here.

## Main definitions

* `TauCeti.SpinCStructure.pulledBackIsoClassAddTorsor`: the `H²(Y; ℤ)` torsor of isomorphism classes
  of `Spinᶜ` structures with a given orientation and a pulled-back first Chern class.

## Main results

* `TauCeti.SpinCStructure.nonempty_twist_equiv_twist_pullback_snd_iff`: `s ⊗ L ≃ s ⊗ pr₂^* (ι^* L)`,
  for a slice `ι : Y → X`, exactly when `c₁(s ⊗ L)` is pulled back.
* `TauCeti.SpinCStructure.firstChernClass_vadd_mem_range_iff`: translation by `b ∈ H²(X; ℤ)`
  preserves pulled-back first Chern classes exactly when `b` is pulled back.
* `TauCeti.SpinCStructure.existsUnique_pullback_snd_vadd_eq`: two classes with pulled-back first
  Chern classes and the same orientation differ by a unique class of `H²(Y; ℤ)`.
* `TauCeti.SpinCStructure.firstChernClass_mem_range_iff_exists_twist_pullback_snd_equiv`: relative
  to a reference `s`, they are the twists `s ⊗ pr₂^* Q` by circle bundles `Q` over `Y`.
* `TauCeti.SpinCStructure.firstChernClass_mem_range_iff_exists_equiv_pullback_snd`: on `pr₂^* W`,
  they are the pullbacks of the `Spinᶜ` structures on `W`.
* `TauCeti.SpinCStructure.exists_equiv_pullback_snd_of_interior_eq_zero`: a `Spinᶜ` structure on
  `pr₂^* W` whose determinant line has a connection without circle curvature is pulled back from
  `Y`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* D. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, §5.2.
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative Limits MonoidalCategory Module
open TauCeti.OrthonormalFrameLift.IsoClass (mk_eq_mk_iff fiberOrientation_mk)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

/-- The pullback `pr₂^* : H²(Y; ℤ) →+ H²((ℝ / pℤ) × Y; ℤ)` along the projection, on the groups in
which transition classes take values. -/
local macro "pr₂^*[" p:term ", " Y:term "]" : term =>
  `(ConcreteCategory.hom ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom ⟨(Prod.snd : AddCircle $p × $Y → $Y), continuous_snd⟩) 2)))

/-- The classes of `H²((ℝ / pℤ) × Y; ℤ)` pulled back from `Y`, in the coefficients `ULift ℤ` in
which first Chern classes take values. -/
local macro "range_pr₂^*[" p:term ", " Y:term "]" : term =>
  `(LinearMap.range (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
    (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (TopCat.ofHom ⟨(Prod.snd : AddCircle $p × $Y → $Y), continuous_snd⟩) 2).hom)

variable {p : ℝ} [Fact (0 < p)] {Y : Type} [TopologicalSpace Y]
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y] [IsManifold I ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} [NeZero n]

omit [Fact (0 < p)] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y] in
/-- The pullback `pr₂^*` is injective on `H²(Y; ℤ)`, since `pr₂` has a section. -/
private theorem pullback_snd_injective : Function.Injective pr₂^*[p, Y] := by
  have h : TopCat.ofHom ⟨fun y : Y ↦ ((0 : AddCircle p), y), by fun_prop⟩ ≫
      TopCat.ofHom ⟨(Prod.snd : AddCircle p × Y → Y), continuous_snd⟩ = 𝟙 (TopCat.of Y) := rfl
  exact Function.LeftInverse.injective (g := TopCat.singularCohomologyMap
    (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ) _ 2) fun c ↦
      TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id h c

section Action

variable {V : AddCircle p × Y → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- **Integral pullback of twists, in transition classes.** Let `s` be a `Spinᶜ` structure on
`(ℝ / pℤ) × Y` whose first Chern class is pulled back from `Y`, and `L` a smooth principal circle
bundle. The first Chern class of the twist `s ⊗ L` is pulled back from `Y` exactly when the
transition class of `L` is. -/
theorem firstChernClass_twist_mem_range_iff_circleBundleTransitionClass_mem_range
    (L : AddCircle p × Y → Type) [TopologicalSpace (TotalSpace Circle L)]
    [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)]
    [PrincipalBundle Circle L] [ContMDiffFiberBundle ∞ Circle L (𝓘(ℝ).prod I) (𝓡 1)]
    (s : SpinCStructure F V n) (hs : s.firstChernClass ∈ range_pr₂^*[p, Y]) :
    (s.twist L).firstChernClass ∈ range_pr₂^*[p, Y] ↔
      circleBundleTransitionClass L (𝓘(ℝ).prod I) ∈ Set.range pr₂^*[p, Y] :=
  (TopCat.uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff _ _ 2 _).symm.trans <|
    (firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff_exists_equivariant_pullback
      (I := I) L s ((TopCat.uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff
        _ _ 2 _).2 hs) 0).trans
      (circleBundleTransitionClass_mem_range_snd_iff_exists_equivariant_pullback (P := L)
        (IS := 𝓘(ℝ)) (IN := I) 0).symm

/-- **A twist with pulled-back first Chern class is the twist by a pulled-back bundle.** Let `s` be
a `Spinᶜ` structure on `(ℝ / pℤ) × Y` whose first Chern class is pulled back from `Y`, `L` a smooth
principal circle bundle, `s₀` a point of the circle and `ι : Y → (ℝ / pℤ) × Y`, `y ↦ (s₀, y)`. Then
`s ⊗ L ≃ s ⊗ pr₂^* (ι^* L)` exactly when the first Chern class of `s ⊗ L` is pulled back from `Y`,
two-torsion included. -/
theorem nonempty_twist_equiv_twist_pullback_snd_iff
    (L : AddCircle p × Y → Type) [TopologicalSpace (TotalSpace Circle L)]
    [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)]
    [PrincipalBundle Circle L] [ContMDiffFiberBundle ∞ Circle L (𝓘(ℝ).prod I) (𝓡 1)]
    (s : SpinCStructure F V n) (hs : s.firstChernClass ∈ range_pr₂^*[p, Y]) (s₀ : AddCircle p) :
    letI (x : AddCircle p × Y) := nonempty_fiber_of_nonempty Circle L x
    letI ι : C^∞⟮I, Y; 𝓘(ℝ).prod I, AddCircle p × Y⟯ := .prodMk (.const s₀) .id
    letI (y : Y) := nonempty_fiber_of_nonempty Circle ((ι : Y → AddCircle p × Y) *ᵖ L) y
    letI pr₂ : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯ := .snd
    Nonempty ((s.twist L).Equiv
        (s.twist ((pr₂ : AddCircle p × Y → Y) *ᵖ ((ι : Y → AddCircle p × Y) *ᵖ L)))) ↔
      (s.twist L).firstChernClass ∈ range_pr₂^*[p, Y] :=
  (nonempty_twist_equiv_twist_pullback_iff (.snd : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯)
    (.prodMk (.const s₀) .id) (fun _ ↦ rfl) s L).trans
      (firstChernClass_twist_mem_range_iff_circleBundleTransitionClass_mem_range I L s hs).symm

/-- **The classes which preserve pulled-back first Chern classes.** Let `c` be an isomorphism class
of `Spinᶜ` structures on `(ℝ / pℤ) × Y` whose first Chern class is pulled back from `Y`. For
`b ∈ H²((ℝ / pℤ) × Y; ℤ)`, the first Chern class of the translate `b +ᵥ c` is pulled back from `Y`
exactly when `b` is, although it only sees `2 b`. -/
theorem firstChernClass_vadd_mem_range_iff (b : H²(AddCircle p × Y; ℤ)) (c : IsoClass F V n)
    (hc : c.firstChernClass ∈ range_pr₂^*[p, Y]) :
    letI := isoClassAddAction (𝓘(ℝ).prod I) (F := F) (V := V) (n := n)
    (b +ᵥ c).firstChernClass ∈ range_pr₂^*[p, Y] ↔ b ∈ Set.range pr₂^*[p, Y] := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨L, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq (𝓘(ℝ).prod I) b
  rw [IsoClass.firstChernClass_mk] at hc
  rw [circleBundleTransitionClass_vadd_mk, IsoClass.firstChernClass_mk]
  exact firstChernClass_twist_mem_range_iff_circleBundleTransitionClass_mem_range I L s hc

variable [ContinuousFiberNorm F V] (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))

/-- **Two classes of `Spinᶜ` structures with pulled-back first Chern classes differ by a unique
class of `H²(Y; ℤ)`**, when they induce the same orientation. -/
theorem existsUnique_pullback_snd_vadd_eq {c d : IsoClass F V n}
    (hc : c.firstChernClass ∈ range_pr₂^*[p, Y])
    (hd : d.firstChernClass ∈ range_pr₂^*[p, Y])
    (h : c.fiberOrientation det_toSpecialOrthogonal_pos o =
      d.fiberOrientation det_toSpecialOrthogonal_pos o) :
    letI := isoClassAddAction (𝓘(ℝ).prod I) (F := F) (V := V) (n := n)
    ∃! a : H²(Y; ℤ), pr₂^*[p, Y] a +ᵥ c = d := by
  obtain ⟨b, rfl, hb⟩ := existsUnique_vadd_eq (𝓘(ℝ).prod I) o h
  obtain ⟨a, rfl⟩ := (firstChernClass_vadd_mem_range_iff I b c hc).1 hd
  exact ⟨a, rfl, fun a' ha' ↦ pullback_snd_injective (hb _ ha')⟩

/-- **The `H²(Y; ℤ)` torsor of `Spinᶜ` structures on `(ℝ / pℤ) × Y` with pulled-back first Chern
class.** Over a compact manifold `Y`, the isomorphism classes of `Spinᶜ` structures on `V` which
induce a given orientation `σ` and whose first Chern class is pulled back from `Y` form a torsor
under `H²(Y; ℤ)`, acting by twisting by pulled-back circle bundles, when there are any. It is not
an instance, since the model with corners cannot be inferred. -/
@[implicit_reducible]
def pulledBackIsoClassAddTorsor (σ : ∀ x, Orientation ℝ (V x) (Fin n))
    [hne : Nonempty {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ ∧
      c.firstChernClass ∈ range_pr₂^*[p, Y]}] :
    AddTorsor (H²(Y; ℤ))
      {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ ∧
        c.firstChernClass ∈ range_pr₂^*[p, Y]} :=
  letI := isoClassAddAction (𝓘(ℝ).prod I) (F := F) (V := V) (n := n)
  { vadd a c := ⟨pr₂^*[p, Y] a +ᵥ c.val,
      (fiberOrientation_vadd _ _ c.val o).trans c.property.1,
      (firstChernClass_vadd_mem_range_iff I _ c.val c.property.2).2 ⟨a, rfl⟩⟩
    zero_vadd c := Subtype.ext <|
      (congrArg (· +ᵥ c.val) (map_zero pr₂^*[p, Y])).trans (zero_vadd _ c.val)
    add_vadd a b c := Subtype.ext <|
      (congrArg (· +ᵥ c.val) (map_add pr₂^*[p, Y] a b)).trans (add_vadd _ _ c.val)
    vsub d c := (existsUnique_pullback_snd_vadd_eq I o c.property.2 d.property.2
      (c.property.1.trans d.property.1.symm)).choose
    nonempty := hne
    vsub_vadd' d c := Subtype.ext
      (existsUnique_pullback_snd_vadd_eq I o c.property.2 d.property.2
        (c.property.1.trans d.property.1.symm)).choose_spec.1
    vadd_vsub' a c := pullback_snd_injective <| vadd_left_injective _ c.val
      (existsUnique_pullback_snd_vadd_eq I o c.property.2
        ((firstChernClass_vadd_mem_range_iff I _ c.val c.property.2).2 ⟨a, rfl⟩)
        (c.property.1.trans
          ((fiberOrientation_vadd _ _ c.val o).trans c.property.1).symm)).choose_spec.1 }

/-- The action in the `H²(Y; ℤ)` torsor is the action of the pulled-back classes on isomorphism
classes of `Spinᶜ` structures. -/
@[simp]
theorem coe_vadd_pulledBackIsoClassAddTorsor (σ : ∀ x, Orientation ℝ (V x) (Fin n))
    [Nonempty {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ ∧
      c.firstChernClass ∈ range_pr₂^*[p, Y]}]
    (a : H²(Y; ℤ))
    (c : {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ ∧
      c.firstChernClass ∈ range_pr₂^*[p, Y]}) :
    letI := isoClassAddAction (𝓘(ℝ).prod I) (F := F) (V := V) (n := n)
    letI := pulledBackIsoClassAddTorsor I (F := F) o σ
    (a +ᵥ c).val = pr₂^*[p, Y] a +ᵥ c.val :=
  (rfl)

/-- **The `Spinᶜ` structures with pulled-back first Chern classes are the twists by pulled-back
circle bundles.** Let `s` be a `Spinᶜ` structure on `(ℝ / pℤ) × Y` whose first Chern class is pulled
back from `Y`, and `t` a `Spinᶜ` structure inducing the same orientation. Then the first Chern class
of `t` is pulled back from `Y` exactly when `t ≃ s ⊗ pr₂^* Q` for a smooth principal circle bundle
`Q` over `Y`. -/
theorem firstChernClass_mem_range_iff_exists_twist_pullback_snd_equiv (s t : SpinCStructure F V n)
    (hs : s.firstChernClass ∈ range_pr₂^*[p, Y])
    (h : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x) :
    letI pr₂ : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯ := .snd
    t.firstChernClass ∈ range_pr₂^*[p, Y] ↔
      ∃ (Q : Y → Type) (_ : TopologicalSpace (TotalSpace Circle Q))
        (_ : ∀ y, TopologicalSpace (Q y)) (_ : FiberBundle Circle Q)
        (_ : ∀ y, MulAction Circleᵐᵒᵖ (Q y)) (_ : PrincipalBundle Circle Q)
        (_ : ContMDiffFiberBundle ∞ Circle Q I (𝓡 1)) (_ : ∀ y, Nonempty (Q y)),
        Nonempty ((s.twist ((pr₂ : AddCircle p × Y → Y) *ᵖ Q)).Equiv t) := by
  let := isoClassAddAction (𝓘(ℝ).prod I) (F := F) (V := V) (n := n)
  constructor
  · intro ht
    obtain ⟨a, ha, -⟩ := existsUnique_pullback_snd_vadd_eq I o (c := .mk s) (d := .mk t)
      (by rwa [IsoClass.firstChernClass_mk]) (by rwa [IsoClass.firstChernClass_mk])
      (by rw [fiberOrientation_mk, fiberOrientation_mk]; exact funext h)
    obtain ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, rfl⟩ := exists_circleBundleTransitionClass_eq I a
    have hQ (y : Y) := nonempty_fiber_of_nonempty Circle Q y
    refine ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, hQ, mk_eq_mk_iff.1 ?_⟩
    rw [← circleBundleTransitionClass_vadd_mk (𝓘(ℝ).prod I), circleBundleTransitionClass_pullback]
    exact ha
  · rintro ⟨Q, _, _, _, _, _, _, _, ⟨φ⟩⟩
    rw [← φ.firstChernClass_eq,
      firstChernClass_twist_mem_range_iff_circleBundleTransitionClass_mem_range I _ s hs,
      circleBundleTransitionClass_pullback]
    exact ⟨_, rfl⟩

end Action

section Pullback

variable {W : Y → Type} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContinuousFiberNorm F W]

/-- **A `Spinᶜ` structure on `(ℝ / pℤ) × Y` with pulled-back first Chern class is pulled back.** Let
`s` be a `Spinᶜ` structure on a vector bundle `W` over a compact manifold `Y`, and `t` a `Spinᶜ`
structure on `pr₂^* W` inducing the pullback of the orientation of `s`. Then the first Chern class
of `t` is pulled back from `Y` exactly when `t` is isomorphic to the pullback of a `Spinᶜ` structure
`t'` on `W`. The structure `t'` is unique up to isomorphism, by
`TauCeti.SpinCStructure.nonempty_pullback_equiv_pullback_iff`. -/
theorem firstChernClass_mem_range_iff_exists_equiv_pullback_snd (s : SpinCStructure F W n)
    (t : SpinCStructure F (⇑(.snd : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯) *ᵖ W) n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (h : ∀ x : AddCircle p × Y, t.fiberOrientation o x = s.fiberOrientation o x.2) :
    t.firstChernClass ∈ range_pr₂^*[p, Y] ↔
      ∃ t' : SpinCStructure F W n, Nonempty
        (t.Equiv (t'.pullback (.snd : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯))) := by
  let pr₂ : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯ := .snd
  rw [exists_equiv_pullback_iff_exists_twist_pullback_equiv pr₂ Prod.snd_surjective s t o h]
  refine firstChernClass_mem_range_iff_exists_twist_pullback_snd_equiv I o (s.pullback pr₂) t ?_
    fun x ↦ (OrthonormalFrameLift.fiberOrientation_pullback s det_toSpecialOrthogonal_pos pr₂ o
      x).trans (h x).symm
  exact ⟨s.firstChernClass, (firstChernClass_pullback s ⟨pr₂, pr₂.contMDiff.continuous⟩).symm⟩

section Connection

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {U : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace G U)]
  [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace ℝ (U x)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U (𝓘(ℝ).prod I)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ G U]
  {cov : CovariantDerivative (𝓘(ℝ).prod I) G U} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : AddCircle p × Y, U x →L[ℝ] U x}

open IsHermitianLine in
/-- **A `Spinᶜ` structure whose determinant line has a connection without circle curvature is
pulled back from `Y`.** Let `Y` be a compact path-connected manifold, `s` a `Spinᶜ` structure on a
vector bundle `W` over `Y`, and `t` a `Spinᶜ` structure on `pr₂^* W` inducing the pulled-back
orientation. Let `(U, J, ∇)` be a Hermitian line over `(ℝ / pℤ) × Y`, oriented by `o'` as a complex
line, with the first Chern class `c₁(t)`, whose real curvature form `f` (with `i F_∇ = -f`)
satisfies `ι_{∂ₛ} f = 0` for the unit field `∂ₛ = (1, 0)` of the circle factor. Then `t` is
isomorphic to the pullback of a `Spinᶜ` structure on `W`. -/
theorem exists_equiv_pullback_snd_of_interior_eq_zero [PathConnectedSpace Y]
    (s : SpinCStructure F W n)
    (t : SpinCStructure F (⇑(.snd : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯) *ᵖ W) n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (h : ∀ x : AddCircle p × Y, t.fiberOrientation o x = s.fiberOrientation o x.2)
    (hL : cov.IsHermitianLine J) (o' : VectorBundleOrientation G U (Fin 2))
    (hJ : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (U x),
      b.toBasis.orientation = o' x ∧ J x (b 0) = b 1)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (cov.lineCurvatureForm J) = 0)
    (hU : o'.eulerClass hL.finrank_eq_two = t.firstChernClass) :
    ∃ t' : SpinCStructure F W n, Nonempty
      (t.Equiv (t'.pullback (.snd : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯))) := by
  refine (firstChernClass_mem_range_iff_exists_equiv_pullback_snd I s t o h).1 ?_
  rw [← hU]
  refine (TopCat.uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff _ _ 2 _).1 ?_
  exact
    uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
      hL o' hJ hι

end Connection

end Pullback

end TauCeti.SpinCStructure
