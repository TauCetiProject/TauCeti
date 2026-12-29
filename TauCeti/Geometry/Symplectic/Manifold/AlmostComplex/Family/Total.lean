/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import Mathlib.Geometry.Manifold.Complex

/-!
# The total structure of a family of almost complex structures

A smooth family `J_p` of almost complex structures on `M`, parametrized by a manifold `P` with an
almost complex structure `j`, is the same thing as the almost complex structure
`(ξ, v) ↦ (j ξ, J_p v)` on `P × M`
(`TauCeti.ContMDiffAlmostComplexStructureFamily.totalStructure`). A map `u` into `P × M` is
pseudoholomorphic for the total structure exactly when its first component is `j`-holomorphic and
its second component is `J_p`-holomorphic at points mapped over `p`
(`TauCeti.ContMDiffAlmostComplexStructureFamily.isPseudoholomorphicAt_totalStructure_iff`). So the
projection to `P` and the inclusions `M → {p} × M` of the fibres are pseudoholomorphic, and a map
into the fibre over `p` is pseudoholomorphic for the total structure exactly when it is
`J_p`-holomorphic
(`TauCeti.ContMDiffAlmostComplexStructureFamily.isPseudoholomorphicAt_prodMk_totalStructure_iff`).

If the family is parametrized by a finite-dimensional complex vector space `W`, such as `ℂ`, then
the first component of a pseudoholomorphic map from a compact connected complex manifold to the
total space is a holomorphic function, hence constant. So these maps are the pairs of a parameter
`τ` and a `J_τ`-holomorphic map
(`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_forall_fst_eq_of_isPseudoholomorphic`). This
turns a statement about curves for one almost complex structure, applied to the total space, into a
statement about curves for a varying one.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (moduli spaces of curves for a path of almost
  complex structures) and Section 8.4 (vertical almost complex structures on a fibration).
-/

public noncomputable section

open Bundle Function
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.ContMDiffAlmostComplexStructureFamily

open SmoothAlmostComplexStructure

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤) (j : SmoothAlmostComplexStructure IP P)

/-- The total structure `(ξ, v) ↦ (j ξ, J_p v)` on `P × M` of a smooth family `J` of almost complex
structures on `M` parametrized by a manifold `P` with an almost complex structure `j`. -/
def totalStructure : SmoothAlmostComplexStructure (IP.prod I) (P × M) :=
  j.prodFamily (fun q ↦ (J.freeze q.1).almostComplexStructureAt q.2)
    J.contMDiff_freeze_almostComplexStructureAt

/-- The total structure acts on the horizontal component of a tangent vector at `(p, x)` by `j` and
on the vertical component by the member `J_p` of the family. -/
@[simp]
theorem totalStructure_apply (q : P × M) (v : TangentSpace (IP.prod I) q) :
    J.totalStructure j q v = (Manifold.tangentSpaceProdEquiv q).symm
      (j q.1 (Manifold.tangentSpaceProdEquiv q v).1,
        J.freezeSmooth q.1 q.2 (Manifold.tangentSpaceProdEquiv q v).2) := by
  rw [totalStructure, prodFamily_apply, freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply]

/-- The projection of the total space to the parameters is pseudoholomorphic. -/
theorem isPseudoholomorphic_fst_totalStructure :
    IsPseudoholomorphic (J.totalStructure j) j (Prod.fst : P × M → P) :=
  isPseudoholomorphic_fst_prodFamily j _ _

variable {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  {i : SmoothAlmostComplexStructure IC C} {u : C → M} {c : C}

/-- **Maps into the total space.** A map `u` into `P × M` is pseudoholomorphic at `c` for the total
structure exactly when its first component is `j`-holomorphic at `c` and its second component is
pseudoholomorphic at `c` for the member `J_p` of the family over `p = (u c).1`. -/
theorem isPseudoholomorphicAt_totalStructure_iff {u : C → P × M} :
    IsPseudoholomorphicAt i (J.totalStructure j) u c ↔
      IsPseudoholomorphicAt i j (fun c ↦ (u c).1) c ∧
        IsPseudoholomorphicAt i (J.freezeSmooth (u c).1) (fun c ↦ (u c).2) c := by
  constructor
  · intro h
    refine ⟨((J.isPseudoholomorphic_fst_totalStructure j).isPseudoholomorphicAt (u c)).comp h, ?_⟩
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      ((hasMFDerivAt_snd (I := IP) (I' := I) _).comp c h.mdifferentiableAt.hasMFDerivAt) fun v ↦ ?_
    have h' := congrArg (fun a : TangentSpace (IP.prod I) (u c) ↦
      (Manifold.tangentSpaceProdEquiv (u c) a).2) (h.mfderiv_apply_commute v)
    simp only [totalStructure_apply, ContinuousLinearEquiv.apply_symm_apply] at h'
    -- `tangentSpaceProdEquiv` is the identity of the underlying pairs, read in the product tangent
    -- space, and the differential of `Prod.snd` takes the second component; both are applied as
    -- terms, since `rw` does not identify the two readings of the tangent space.
    exact (congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_apply (u c) _)).symm.trans <|
      h'.trans <| congrArg (J.freezeSmooth (u c).1 (u c).2)
        (congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_apply (u c) _))
  · rintro ⟨h₁, h₂⟩
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      (h₁.mdifferentiableAt.hasMFDerivAt.prodMk h₂.mdifferentiableAt.hasMFDerivAt) fun v ↦ ?_
    refine Eq.trans ?_ (J.totalStructure_apply j (u c) _).symm
    -- `tangentSpaceProdEquiv` is the identity of the underlying pairs; as above, its evaluation
    -- lemmas are applied as terms.
    refine Eq.trans ?_ (Manifold.tangentSpaceProdEquiv_symm_apply (u c) _).symm
    have hv := Manifold.tangentSpaceProdEquiv_apply (I := IP) (J := I) (u c)
      ((mfderiv IC IP (fun c ↦ (u c).1) c).prod (mfderiv IC I (fun c ↦ (u c).2) c) v)
    exact congrArg₂ Prod.mk
      ((h₁.mfderiv_apply_commute v).trans (congrArg (j (u c).1) (congrArg Prod.fst hv).symm))
      ((h₂.mfderiv_apply_commute v).trans
        (congrArg (J.freezeSmooth (u c).1 (u c).2) (congrArg Prod.snd hv).symm))

/-- **Curves in a fibre.** A map `u` into the fibre over `p` is pseudoholomorphic for the total
structure exactly when it is pseudoholomorphic for the member `J_p` of the family. -/
theorem isPseudoholomorphicAt_prodMk_totalStructure_iff (p : P) :
    IsPseudoholomorphicAt i (J.totalStructure j) (fun c ↦ (p, u c)) c ↔
      IsPseudoholomorphicAt i (J.freezeSmooth p) u c := by
  rw [isPseudoholomorphicAt_totalStructure_iff]
  exact and_iff_right (isPseudoholomorphicAt_const i j p c)

/-- A map `u` into the fibre over `p` is pseudoholomorphic for the total structure exactly when it
is pseudoholomorphic for the member `J_p` of the family. -/
theorem isPseudoholomorphic_prodMk_totalStructure_iff (p : P) :
    IsPseudoholomorphic i (J.totalStructure j) (fun c ↦ (p, u c)) ↔
      IsPseudoholomorphic i (J.freezeSmooth p) u := by
  simp only [isPseudoholomorphic_iff, isPseudoholomorphicAt_prodMk_totalStructure_iff]

/-- The inclusion of the fibre over `p` is pseudoholomorphic from `J_p` to the total structure. -/
theorem isPseudoholomorphic_prodMk_totalStructure (p : P) :
    IsPseudoholomorphic (J.freezeSmooth p) (J.totalStructure j) (Prod.mk p : M → P × M) :=
  (J.isPseudoholomorphic_prodMk_totalStructure_iff j p).2 (isPseudoholomorphic_id _)

/-- **Closed curves in the total space of a family over a complex vector space lie in fibres.** A
pseudoholomorphic map `u` from a compact connected complex manifold to the total space `W × M` of a
family `J` parametrized by a finite-dimensional complex vector space `W` has constant first
component `τ`, and its second component is `J_τ`-holomorphic. -/
theorem exists_forall_fst_eq_of_isPseudoholomorphic {ES S W : Type*} [NormedAddCommGroup ES]
    [NormedSpace ℂ ES] [TopologicalSpace S] [ChartedSpace ES S] [IsManifold 𝓘(ℂ, ES) ∞ S]
    [CompactSpace S] [ConnectedSpace S] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℝ W] (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, W) W ⊤)
    {u : S → W × M}
    (hu : IsPseudoholomorphic (ofComplexManifold ES S) (J.totalStructure (ofComplexManifold W W))
      u) :
    ∃ τ : W, (∀ x, (u x).1 = τ) ∧
      IsPseudoholomorphic (ofComplexManifold ES S) (J.freezeSmooth τ) fun x ↦ (u x).2 := by
  have h := isPseudoholomorphic_ofComplexManifold_iff.1
    ((J.isPseudoholomorphic_fst_totalStructure _).comp hu)
  have := IsManifold.of_le (I := 𝓘(ℂ, ES)) (M := S) (n := ∞) (m := 1) (by simp)
  obtain ⟨τ, hτ⟩ := MDifferentiable.exists_eq_const_of_compactSpace (I := 𝓘(ℂ, ES)) h
  have h1 (x : S) : (u x).1 = τ := congrFun hτ x
  refine ⟨τ, h1, (J.isPseudoholomorphic_prodMk_totalStructure_iff (ofComplexManifold W W) τ).1 ?_⟩
  convert hu using 1
  exact funext fun x ↦ Prod.ext (h1 x).symm rfl

end TauCeti.ContMDiffAlmostComplexStructureFamily
