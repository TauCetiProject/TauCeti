/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Maps into open subsets and superposition operators in the weak Whitney topology

A `C^n` map `f : M → N` whose values lie in an open subset `O` of `N` is a `C^n` map into the open
submanifold `O` (`ContMDiffMap.codRestrictOpens`). The charts of `O` are the restrictions of those
of `N`, so `f` and its restriction have the same coordinate derivatives and pass the same compact
derivative tests (`ContMDiffMap.codRestrictOpens_mem_chartJetSet_iff`). Hence, on the maps with
values in `O`, the restriction is continuous for the weak Whitney topologies
(`ContMDiffMap.continuous_codRestrictOpens_manifoldWeakWhitney`).

Composing with the continuity of postcomposition gives the continuity of superposition operators
whose outer map is only defined on an open set. For maps between normed spaces this reads: if
`g : F → G` is `C^n` on an open set `O`, then `f ↦ g ∘ f` is continuous for the weak Whitney
topologies on the `C^n` maps `f : M → F` with values in `O`, when the model of `M` is locally
compact (`ContMDiffMap.continuous_of_apply_eq_of_contDiffOn`). This is the continuity of Nemytskii
operators in the compact `C^n` topology. It applies for instance to inversion, which is analytic on
the open set of units of a complete normed algebra, acting on the `C^n` maps with invertible values.
Pairs of vector-valued maps are handled by the continuity of pairing
(`ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney`), whose target is the product normed
space with its own model.

## Main declarations

* `ContMDiffMap.codRestrictOpens`: a `C^n` map with values in an open subset, as a map into it.
* `ContMDiffMap.continuous_codRestrictOpens_manifoldWeakWhitney`: codomain restriction is
  continuous.
* `ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney`: postcomposition with a
  `C^n` map defined on an open subset is continuous.
* `ContMDiffMap.continuous_of_apply_eq_of_contDiffOn`: the same for a map of normed spaces that is
  `C^n` on an open set, in the form of a continuous family of maps.
* `ContMDiffMap.prodMkSpace`, `ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney`: the pair
  of two vector-valued maps, into the product normed space, depends continuously on them.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (the weak topology).
-/

public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J n N]

/-! ### Codomain restriction to an open subset -/

/-- A `C^n` map with values in an open subset `O` of the target, as a `C^n` map into `O`. -/
def codRestrictOpens (f : C^n⟮I, M; J, N⟯) (O : Opens N) (hf : ∀ x, f x ∈ O) :
    C^n⟮I, M; J, O⟯ :=
  ⟨fun x ↦ ⟨f x, hf x⟩, fun x ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := O) _ univ x).mp (f.contMDiff x)⟩

omit [IsManifold I n M] [IsManifold J n N] in
@[simp]
theorem coe_codRestrictOpens_apply (f : C^n⟮I, M; J, N⟯) (O : Opens N) (hf : ∀ x, f x ∈ O)
    (x : M) : (f.codRestrictOpens O hf x : N) = f x :=
  (rfl)

/-- A map and its codomain restriction to an open subset pass the same compact derivative tests:
the charts of the open subset are the restrictions of those of the ambient manifold. -/
theorem codRestrictOpens_mem_chartJetSet_iff (f : C^n⟮I, M; J, N⟯) (O : Opens N)
    (hf : ∀ x, f x ∈ O) {x : M} {y : O} {m : ℕ} {K : Set (extChartAt I x).target}
    {V : Set (E [×m]→L[𝕜] F)} :
    f.codRestrictOpens O hf ∈ chartJetSet x y m K V ↔ f ∈ chartJetSet x (y : N) m K V := by
  have hchart : extChartAt J y ∘ f.codRestrictOpens O hf = extChartAt J (y : N) ∘ f :=
    funext fun z ↦ O.extChartAt_apply y _
  simp only [mem_chartJetSet, O.extChartAt_source_eq, coe_codRestrictOpens_apply]
  rw [← Function.comp_assoc, hchart, Function.comp_assoc]

variable (I M) in
/-- **Codomain restriction is continuous.** On the `C^n` maps with values in an open subset `O`,
restricting the codomain to `O` is continuous for the weak Whitney topologies. -/
theorem continuous_codRestrictOpens_manifoldWeakWhitney (O : Opens N) :
    Continuous (fun f : {f : C^n⟮I, M; J, N⟯ // ∀ x, f x ∈ O} ↦
      f.val.codRestrictOpens O f.property) := by
  refine continuous_manifoldWeakWhitney_iff.mpr fun x y m hm K hK V hV ↦ ?_
  have hpre : (fun f : {f : C^n⟮I, M; J, N⟯ // ∀ x, f x ∈ O} ↦
      f.val.codRestrictOpens O f.property) ⁻¹' chartJetSet x y m K V =
      Subtype.val ⁻¹' chartJetSet x (y : N) m K V := by
    ext f
    exact codRestrictOpens_mem_chartJetSet_iff f.val O f.property
  rw [hpre]
  exact (isOpen_chartJetSet x (y : N) m hm hK hV).preimage continuous_subtypeVal

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' n P]
  [LocallyCompactSpace E]

variable (I M) in
/-- **Superposition with a map on an open subset is continuous.** For a `C^n` map `g` defined on an
open subset `O` of `N`, the map `f ↦ g ∘ f`, on the `C^n` maps `f : M → N` with values in `O`, is
continuous for the weak Whitney topologies, when the model of `M` is locally compact. -/
theorem continuous_comp_codRestrictOpens_manifoldWeakWhitney (O : Opens N)
    (g : C^n⟮J, O; I', P⟯) :
    Continuous (fun f : {f : C^n⟮I, M; J, N⟯ // ∀ x, f x ∈ O} ↦
      g.comp (f.val.codRestrictOpens O f.property)) :=
  (continuous_postcomp_manifoldWeakWhitney g).comp
    (continuous_codRestrictOpens_manifoldWeakWhitney I M O)

/-! ### Superposition operators between normed spaces -/

omit [IsManifold J n N] in
/-- **Continuity of superposition operators.** Let `g : F → G` be `C^n` on an open set `O`, and let
`f p` be a continuous family of `C^n` maps `M → F` with values in `O`, for a locally compact model
of `M`. Then a family of `C^n` maps `s p` with `s p x = g (f p x)` is continuous for the weak
Whitney topologies. -/
theorem continuous_of_apply_eq_of_contDiffOn {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {O : Set F} (hO : IsOpen O) {g : F → G} (hg : ContDiffOn 𝕜 n g O)
    {X : Type*} [TopologicalSpace X] {f : X → C^n⟮I, M; 𝓘(𝕜, F), F⟯} (hf : Continuous f)
    (hfO : ∀ p x, f p x ∈ O) {s : X → C^n⟮I, M; 𝓘(𝕜, G), G⟯}
    (hs : ∀ p x, s p x = g (f p x)) : Continuous s := by
  let O' : Opens F := ⟨O, hO⟩
  -- The outer map, as a `C^n` map on the open submanifold `O'`.
  let g' : C^n⟮𝓘(𝕜, F), O'; 𝓘(𝕜, G), G⟯ :=
    ⟨fun y ↦ g y, fun y ↦ contMDiffAt_subtype_iff.mpr
      (hg.contDiffAt (hO.mem_nhds y.property)).contMDiffAt⟩
  have hc := (continuous_comp_codRestrictOpens_manifoldWeakWhitney I M O' g').comp
    (hf.subtype_mk fun p ↦ hfO p)
  exact hc.congr fun p ↦ ContMDiffMap.ext fun x ↦ (hs p x).symm

/-! ### Pairing of vector-valued maps -/

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

omit [IsManifold I n M] [LocallyCompactSpace E] in
/-- The pair `x ↦ (f x, f' x)` of two vector-valued `C^n` maps, as a map into the normed space
`F × F'` with its own model `𝓘(𝕜, F × F')`, rather than into the product manifold with the product
model as for `ContMDiffMap.prodMk`. -/
def prodMkSpace (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (f' : C^n⟮I, M; 𝓘(𝕜, F'), F'⟯) :
    C^n⟮I, M; 𝓘(𝕜, F × F'), F × F'⟯ :=
  ⟨fun x ↦ (f x, f' x), f.contMDiff.prodMk_space f'.contMDiff⟩

omit [IsManifold I n M] [LocallyCompactSpace E] in
@[simp]
theorem prodMkSpace_apply (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (f' : C^n⟮I, M; 𝓘(𝕜, F'), F'⟯) (x : M) :
    f.prodMkSpace f' x = (f x, f' x) :=
  (rfl)

variable (I M) in
/-- **Pairing into the product normed space is continuous.** The pair `x ↦ (f x, f' x)` of two
vector-valued `C^n` maps, as a map into the normed space `F × F'`, depends continuously on the two
maps in the weak Whitney topologies, when the model of `M` is locally compact. -/
theorem continuous_prodMkSpace_manifoldWeakWhitney :
    Continuous (fun f : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × C^n⟮I, M; 𝓘(𝕜, F'), F'⟯ ↦
      f.1.prodMkSpace f.2) := by
  -- The pair is `inl ∘ f - (-inr) ∘ f'`, built from postcompositions and a difference.
  let L₁ : C^n⟮𝓘(𝕜, F), F; 𝓘(𝕜, F × F'), F × F'⟯ :=
    ⟨ContinuousLinearMap.inl 𝕜 F F', (ContinuousLinearMap.inl 𝕜 F F').contDiff.contMDiff⟩
  let L₂ : C^n⟮𝓘(𝕜, F'), F'; 𝓘(𝕜, F × F'), F × F'⟯ :=
    ⟨-ContinuousLinearMap.inr 𝕜 F F', (-ContinuousLinearMap.inr 𝕜 F F').contDiff.contMDiff⟩
  have hc := continuous_sub_manifoldWeakWhitney.comp
    (((continuous_postcomp_manifoldWeakWhitney (I := I) (M := M) L₁).comp continuous_fst).prodMk
      ((continuous_postcomp_manifoldWeakWhitney (I := I) (M := M) L₂).comp continuous_snd))
  refine hc.congr fun f ↦ ContMDiffMap.ext fun x ↦ ?_
  -- The values of the postcompositions by `L₁` and `L₂` are those of the linear maps; `simp` does
  -- not see through the subtype coercions of the bundled maps.
  change ContinuousLinearMap.inl 𝕜 F F' (f.1 x) - -ContinuousLinearMap.inr 𝕜 F F' (f.2 x) =
    (f.1 x, f.2 x)
  simp

end ContMDiffMap
