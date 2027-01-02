/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ
import TauCeti.Analysis.Complex.Oka.Coherence
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# The holomorphic structure sheaf is coherent

Let `X` be a finite-dimensional complex manifold without boundary. Oka's theorem says that the
sheaf `𝒪_X` of holomorphic functions on `X` is a coherent sheaf of rings: for finitely many
holomorphic functions `s₁, …, s_n` on an open subset `U` of `X`, the sheaf of relations
`∑ i, c_i s_i = 0` is of finite type (`TauCeti.holomorphicStructureSheaf.isCoherentRing`).

With this instance the theory of coherent sheaves of modules over a coherent sheaf of rings applies
to `𝒪_X`. A sheaf of `𝒪_X`-modules is of finite presentation if and only if it is of finite type
and the relations between finitely many of its sections are of finite type
(`SheafOfModules.isFinitePresentation_iff_of_isCoherentRing`), and the sheaves of modules of finite
presentation are closed under kernels
(`TauCeti.SheafOfModules.isClosedUnderKernels_isFinitePresentation`).

The analytic content is Oka's theorem for germs of functions on `ℂⁿ`, `TauCeti.oka_coherence`: near
a given point finitely many relations generate the relations at all points. The proof reads the
sections in a chart at the point. It uses that a tuple of germs at `y` is a relation between the
germs of the `s_i` exactly when functions representing it satisfy the relation near `y`
(`TauCeti.holomorphicStructureSheaf.mem_germRelations_iff_eventually`).

## References

* K. Oka, *Sur les fonctions analytiques de plusieurs variables. VII. Sur quelques notions
  arithmétiques*, Bull. Soc. Math. France 78 (1950), 1–27.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter II, §3.
* H. Grauert, R. Remmert, *Coherent Analytic Sheaves*, Chapter 2, §5.
-/

public section

open CategoryTheory Filter Opposite TopologicalSpace Topology
open TauCeti.SheafOfModules (germRelations germRelations_unit ringCatSheaf)
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- Let `s i` be finitely many holomorphic functions on `U`, and let the functions `g i` represent
the holomorphic germs `c i` at `y ∈ U`. The `c i` are a relation between the germs of the `s i` if
and only if `∑ i, g i * s i` vanishes near `y`. -/
theorem mem_germRelations_iff_eventually {ι : Type*} [Fintype ι] {U : Opens X} {y : X} (hy : y ∈ U)
    (s : ι → (holomorphicStructureSheaf I X).obj.obj (op U))
    {c : ι → (holomorphicStructureSheaf I X).presheaf.stalk y} {g : ι → X → ℂ}
    (hc : ∀ i, toFilterGerm I X y (𝓝 y) le_rfl (c i) = g i) :
    c ∈ germRelations (M := SheafOfModules.unit (ringCatSheaf (holomorphicStructureSheaf I X)))
        s y hy ↔ ∀ᶠ z in 𝓝 y, ∑ i, g i z * extend (s i) z = 0 := by
  rw [germRelations_unit, LinearMap.mem_ker, Fintype.linearCombination_apply]
  exact eq_zero_iff_of_toFilterGerm_eq (toFilterGerm_sum_mul le_rfl (fun i _ ↦ hc i) fun i _ ↦
    toFilterGerm_germ le_rfl hy (s i) _ fun z ↦ (extend_apply _ z).symm)

variable [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I 1 X]

/-- **Oka's coherence theorem.** The sheaf of holomorphic functions on a finite-dimensional complex
manifold without boundary is a coherent sheaf of rings. -/
instance isCoherentRing : (holomorphicStructureSheaf I X).IsCoherentRing where
  isFinitelySpannedNear_fin U n s x hx := by
    have : IsManifold I ω X := .of_ne_zero ω one_ne_zero ‹_›
    let e := chartAt H x
    have he : e ∈ IsManifold.maximalAtlas I ω X := IsManifold.chart_mem_maximalAtlas x
    have hxe : x ∈ e.source := mem_chart_source H x
    let φ := e.extend I
    -- by Oka's theorem, finitely many `r j` generate the relations between the coordinate
    -- expressions of the `s i` at all points of a neighbourhood `V` of `φ x`
    obtain ⟨V, hV, m, r, hr, hrel, hgen⟩ := oka_coherence fun i ↦
      (exists_toFilterGerm_nhds_eq_iff_analyticAt_comp_extend_symm he hxe).1
        ⟨_, toFilterGerm_germ le_rfl hx (s i) _ fun z ↦ (extend_apply _ z).symm⟩
    let W : Opens X := U ⊓ ⟨e.source ∩ φ ⁻¹' interior V,
      e.isOpen_extend_preimage isOpen_interior⟩
    have hWV {y : X} (hy : y ∈ W) : φ y ∈ V := interior_subset hy.2.2
    have hxW : x ∈ W := ⟨hx, hxe, mem_interior_iff_mem_nhds.2 hV⟩
    -- the functions `r j i ∘ φ` on `W` are the required relations between the `s i`
    let ρ (j : Fin m) (i : Fin n) : (holomorphicStructureSheaf I X).obj.obj (op W) :=
      ofContMDiff (fun y : W ↦ (r j i ∘ φ) y) fun y ↦ contMDiffAt_subtype_iff.2 <|
        (contMDiffAt_modelSpace_omega_iff_analyticAt.2 (hr j i _ (hWV y.property))).comp y.val
          (e.contMDiffAt_extend he y.property.2.1)
    refine .of_span inf_le_left hxW ρ fun y hy ↦ ?_
    have hye : y ∈ e.source := hy.2.1
    have hρ (j : Fin m) (i : Fin n) := toFilterGerm_germ le_rfl hy (ρ j i) (r j i ∘ φ)
      fun z ↦ ofContMDiff_apply _ _ z
    refine le_antisymm (Submodule.span_le.2 ?_) fun c hc ↦ ?_
    · rintro _ ⟨j, rfl⟩
      refine (mem_germRelations_iff_eventually hy.1 s (hρ j)).2 ?_
      filter_upwards [W.isOpen.mem_nhds hy] with z hz
      have h := hrel j (φ z) (hWV hz)
      simp only [Function.comp_apply] at h ⊢
      rwa [e.extend_left_inv hz.2.1] at h
    · -- in coordinates a relation `c` at `y` is a combination of the `r j` with coefficients `b j`
      choose g _ hg using fun i ↦ exists_toFilterGerm_eq y (c i)
      have hsymm := (e.continuousAt_extend_symm (I := I) hye).tendsto
      rw [e.extend_left_inv hye] at hsymm
      obtain ⟨b, hb, hgb⟩ := hgen (φ y) (hWV hy) (fun i ↦ g i ∘ φ.symm)
        (fun i ↦ (exists_toFilterGerm_nhds_eq_iff_analyticAt_comp_extend_symm he hye).1
          ⟨_, hg i _ le_rfl⟩)
        (hsymm.eventually ((mem_germRelations_iff_eventually hy.1 s fun i ↦ hg i _ le_rfl).1 hc))
      choose β hβ using fun j ↦ exists_toFilterGerm_nhds_eq_comp_extend he hye (hb j)
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨β, funext fun i ↦ ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine toFilterGerm_nhds_injective y ?_
      rw [toFilterGerm_sum_mul le_rfl (fun j _ ↦ hβ j) fun j _ ↦ hρ j i, hg i _ le_rfl, Germ.coe_eq]
      filter_upwards [(e.continuousAt_extend hye).eventually (hgb i),
        e.open_source.mem_nhds hye] with z hz hz'
      exact hz.symm.trans (congrArg (g i) (e.extend_left_inv hz'))

end TauCeti.holomorphicStructureSheaf
