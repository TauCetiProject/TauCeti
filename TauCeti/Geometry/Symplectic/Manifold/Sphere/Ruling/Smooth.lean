/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli
public import TauCeti.Geometry.Symplectic.Manifold.TransverseRulings
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Manifold.SmoothEmbedding.DefiningEquation
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Evaluation
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Bidegree
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Evaluation
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Intersection
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Recognition
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Regularity

/-!
# Smooth transverse rulings of `S² × S²` by pseudoholomorphic spheres

Let `S² = OnePoint ℂ` be the Riemann sphere and let `J` be an almost complex structure on `S² × S²`
tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`. Suppose that there are `J`-holomorphic
spheres `u` and `v` of bidegrees `(1, 0)` and `(0, 1)`, and that all `J`-holomorphic spheres of
these two bidegrees are embedded. Then through each point passes exactly one sphere of each class
(`TauCeti.isPartition_setOf_range_mk_mem_bidegreeMarkedSphereModuli`). This file proves that the two
partitions are smooth transverse rulings
(`TauCeti.exists_isTransverseRulingPair_of_mk_mem_bidegreeMarkedSphereModuli`): there are smooth
submersions `p` and `q` from `S² × S²` onto `S²` whose fibres are the spheres of bidegree `(1, 0)`
and `(0, 1)`. So the map that sends `(s, t)` to the intersection point of the sphere of bidegree
`(1, 0)` through `v t` and the sphere of bidegree `(0, 1)` through `u s` is a diffeomorphism
(`TauCeti.exists_diffeomorph_range_inter_range_eq_singleton_of_mk_mem`), and every closed form that
tames `J` is symplectomorphic to a split form
(`TauCeti.exists_diffeomorph_mpullback_eq_prod_smul_fubiniStudyForm_of_mk_mem`).

**The projection.** A sphere of bidegree `(1, 0)` meets `v` in exactly one point `v t`, and `p` has
the value `t` on it. We call `p` the label of the leaves on `v`.

**Smoothness off `v`.** Let `x₀` be a point off `v`, on the sphere `f` of bidegree `(1, 0)`. Say
`x₀ = f y` and `f y'` is on `v`, so `y ≠ y'`. Let `k = 0` be a local equation of `v` near `f y'`.
For `x` near `x₀` there is a sphere `V x` of bidegree `(1, 0)` near `f` whose value at `y` is `x`
and whose value at `y'` is a zero of `k`. This is a problem with prescribed values at two points. It
is solvable since `f` is regular for every `J`, meets `v` transversally, and can be reparametrized
near `y'` with `y` fixed. The value of `V x` at `y'` depends smoothly on `x`
(`TauCeti.exists_contMDiffAt_isPseudoholomorphic_apply_eq_apply_eq`), and this value is `v (p x)`.

**Smoothness on `v`.** The leaf through a point `x₀` of `v` also meets another sphere `v₂` of
bidegree `(0, 1)`, which does not contain `x₀`. If `p₂` is the label on `v₂`, then
`p = p ∘ v₂ ∘ p₂`, where `p₂` is smooth at `x₀` and `p` is smooth at `v₂ (p₂ x₀)`.

That the spheres are embedded, and that they exist, are hypotheses here. The smooth dependence of
the rulings on a parameter of `J` is not treated.

## Main results

* `TauCeti.exists_isTransverseRulingPair_of_mk_mem_bidegreeMarkedSphereModuli`: the spheres of the
  two ruling classes are the leaves of two smooth transverse rulings.
* `TauCeti.exists_diffeomorph_range_inter_range_eq_singleton_of_mk_mem`: the diffeomorphism of
  `S² × S²` by intersections of the leaves.
* `TauCeti.exists_diffeomorph_mpullback_eq_prod_smul_fubiniStudyForm_of_mk_mem`: closed forms that
  tame `J` are symplectomorphic to split forms.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4.
-/

public section

noncomputable section

open Filter Function Module Set Topology TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff MatrixGroups Topology TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

attribute [local instance low] chartedSpaceProd

/-- `S² × S²` with its product charts, read with values in the normed space `ℂ × ℂ` as embedded
pseudoholomorphic curves require. -/
local instance instIsManifoldProdRulingSmooth :
    IsManifold (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ × OnePoint ℂ) :=
  IsManifold.prod (OnePoint ℂ) (OnePoint ℂ)

/-- The product model of `ℂ × ℂ`, read with values in the normed space `ℂ × ℂ`, has no boundary. -/
local instance instBoundarylessProdRulingSmooth :
    ModelWithCorners.Boundaryless (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) :=
  ModelWithCorners.range_eq_univ_prod _ _

/-- The real dimension of `ℂ × ℂ` is twice the complex dimension of the model fibre `ℂ²`. -/
local instance instFactFinrankRulingSmooth :
    Fact (finrank ℝ (ℂ × ℂ) = 2 * finrank ℂ (Fin 2 → ℂ)) :=
  ⟨by rw [finrank_real_complex_prod]; simp⟩

/-- The real model of the four-manifold `S² × S²`. -/
local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)

/-- The orientation of the Riemann sphere as a complex manifold. -/
local notation "oS" => (Manifold.Orientation.reindex
  (finCongr (Eq.trans (Eq.symm (finrank_real_of_complex ℂ)) Complex.finrank_real_complex))
  (complexManifoldOrientation ℂ (OnePoint ℂ)))

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {m n : ℤ} {u v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z w : OnePoint ℂ}

/-! ### Smooth families of ruling spheres -/

/-- If a function `k` vanishes along `v` and is regular at `v t = x`, then its derivative is onto on
every complement of the tangent space of `v` at `x`. -/
private theorem exists_mvfderiv_mfderiv_eq_of_isCompl {k : OnePoint ℂ × OnePoint ℂ → ℂ}
    {f g : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ} {s t : OnePoint ℂ} (hst : f s = g t)
    (hk : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) k (g t)) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) I₂ g t)
    (hkr : IsRegularPoint I₂ 𝓘(ℝ, ℂ) k (g t)) (hkg : ∀ᶠ t' in 𝓝 t, (k ∘ g) t' = 0)
    (hc : IsCompl ((mfderiv 𝓘(ℝ, ℂ) I₂ f s).range : Submodule ℝ (ℂ × ℂ))
      ((mfderiv 𝓘(ℝ, ℂ) I₂ g t).range : Submodule ℝ (ℂ × ℂ))) (c : ℂ) :
    ∃ a, mvfderiv I₂ k (f s) (mfderiv 𝓘(ℝ, ℂ) I₂ f s a) = c := by
  obtain ⟨b, hb⟩ := (isRegularPoint_iff.1 hkr) c
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨a', rfl⟩, hab⟩ :=
    Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := (b : ℂ × ℂ))))
  -- `dk` vanishes on the tangent space of `g`, since `k ∘ g = 0` near `t`.
  have h0 : mfderiv I₂ 𝓘(ℝ, ℂ) k (g t) (mfderiv 𝓘(ℝ, ℂ) I₂ g t a') = 0 := by
    have h := (mfderiv_comp t hk hg).symm.trans
      ((Filter.EventuallyEq.mfderiv_eq (f₁ := fun _ ↦ (0 : ℂ)) (Filter.EventuallyEq.symm hkg)
        ).symm.trans mfderiv_const)
    exact DFunLike.congr_fun h a'
  refine ⟨a, ?_⟩
  rw [hst]
  refine Eq.trans ?_ hb
  rw [← hab]
  exact ((map_add (mfderiv I₂ 𝓘(ℝ, ℂ) k (g t)) _ _).trans
    ((congrArg (_ + ·) h0).trans (add_zero _))).symm

/-- The smooth `J`-holomorphic maps near a sphere of bidegree `(m, n)` are nonconstant and of the
same bidegree. -/
private theorem eventually_exists_mk_mem
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) :
    ∀ᶠ f : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) in 𝓝 u.toContinuousMap,
      ContMDiff 𝓘(ℝ, ℂ) I₂ ∞ f →
        IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J f →
          ∃ f' : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ), f'.toContinuousMap = f ∧
            Quotient.mk _ (f', z) ∈ bidegreeMarkedSphereModuli J m n := by
  have hc : Continuous fun f : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) ↦
      (Quotient.mk _ (f, z) :
        MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) :=
    continuous_quotient_mk'.comp (.prodMk_left z)
  have hW := hc.tendsto u ((isLocallyConstant_markedSphereBidegree.isOpen_fiber (m, n)).mem_nhds
    (markedSphereBidegree_eq_of_mem hu))
  filter_upwards [NonconstantMap.isOpenEmbedding_toContinuousMap.image_mem_nhds.2 hW]
  rintro _ ⟨f, hfd, rfl⟩ hfs hfh
  have hd := (markedSphereBidegree_mk_of_contMDiff hfs z).symm.trans hfd
  exact ⟨f, rfl, mk_mem_bidegreeMarkedSphereModuli_iff.2
    ⟨hfs, hfh, congrArg Prod.fst hd, congrArg Prod.snd hd⟩⟩

/-- `f^*(T(S² × S²), J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackRulingSmooth
    (f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I₂, OnePoint ℂ × OnePoint ℂ⟯) :
    VectorBundle ℝ (Fin 2 → ℂ) (J.pullbackComplexStructure f).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ (Fin 2 → ℂ) (J.pullbackComplexStructure f).Fiber

/-- **Prescribing a value and a transverse value.** Let `f` be an embedded pseudoholomorphic sphere
of bidegree `(m, n)`, `m n = 0`, let `y ≠ y'`, and let `h` and `k` be functions on `S² × S²`. If
`dh` is onto at `f y`, and `dk` is onto on the tangent plane of `f` at `f y'`, then the solutions
`ξ` of the linearized equation take every pair of values `(dh (ξ y), dk (ξ y'))`: a solution with
the right value at `y` can be corrected by an infinitesimal reparametrization which vanishes at
`y`. -/
private theorem exists_mem_ker_mvfderiv_eq_mvfderiv_eq
    {f : SmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)}
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J f.toContMDiffMap)
    (hdeg : degree oS oS (Prod.fst ∘ f) * degree oS oS (Prod.snd ∘ f) = 0)
    {y y' : OnePoint ℂ} (hy : y ≠ y') {h : OnePoint ℂ × OnePoint ℂ → ℂ × ℂ}
    {k : OnePoint ℂ × OnePoint ℂ → ℂ} (hh : ∀ c : ℂ × ℂ, ∃ b, mvfderiv I₂ h (f y) b = c)
    (hku : ∀ c : ℂ, ∃ a, mvfderiv I₂ k (f y') (mfderiv 𝓘(ℝ, ℂ) I₂ f y' a) = c) (c : ℂ × ℂ)
    (d : ℂ) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL (Fin 2 → ℂ) hhol),
      mvfderiv I₂ h (f y) ((J.pullbackComplexStructure f.toContMDiffMap).fiberEquiv y (ξ y)) = c ∧
        mvfderiv I₂ k (f y')
          ((J.pullbackComplexStructure f.toContMDiffMap).fiberEquiv y' (ξ y')) = d := by
  have hχ : eulerChar (OnePoint ℂ) = 2 :=
    RiemannSurface.eulerChar_eq_two_of_genus_eq_zero RiemannSurface.genus_onePoint_complex
  obtain ⟨b, hb⟩ := hh c
  obtain ⟨ξ, hξ, hξy⟩ :=
    exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_eulerChar_eq_two (Fin 2 → ℂ) hhol
      hχ (f.markedEvaluationLinearization_surjective_of_degree_mul_eq_zero hhol hdeg _ y)
      (((J.pullbackComplexStructure f.toContMDiffMap).fiberEquiv y).symm b)
  obtain ⟨a, ha⟩ := hku (d - mvfderiv I₂ k (f y')
    ((J.pullbackComplexStructure f.toContMDiffMap).fiberEquiv y' (ξ y')))
  obtain ⟨ζ, hζ, hζy, hζy'⟩ :=
    exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_apply_add_of_eulerChar_eq_two
      (Fin 2 → ℂ) hhol hχ hξ hy ((TangentSpace.complexToRealEquiv y').symm a)
  refine ⟨ζ, hζ, ?_, ?_⟩
  · rw [hζy, hξy]
    exact (congrArg _ (((J.pullbackComplexStructure f.toContMDiffMap).fiberEquiv
      y).apply_symm_apply b)).trans hb
  · rw [hζy', map_add, fiberEquiv_differentialSection_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    refine (map_add (mvfderiv I₂ k (f y')) _ _).trans ?_
    exact (congrArg (_ + ·) ha).trans (add_sub_cancel _ _)

/-- **Smooth families of ruling spheres.** Let `u` be an embedded `J`-holomorphic sphere of bidegree
`(m, n)`, `m n = 0`, let `y ≠ y'` be points of `S²`, and let `k` be a smooth function near `u y'`
with values in `ℂ` whose derivative is onto on the tangent plane of `u`. Then for `x` near `u y`
there is a `J`-holomorphic sphere `V x` of the same bidegree with `V x y = x` and
`k (V x y') = k (u y')`, and the point `V x y'` depends smoothly on `x`. -/
private theorem exists_contMDiffAt_mk_mem (hmn : m * n = 0) {y y' : OnePoint ℂ} (hy : y ≠ y')
    (hu : Quotient.mk _ (u, y) ∈ bidegreeMarkedSphereModuli J m n)
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ u) {k : OnePoint ℂ × OnePoint ℂ → ℂ}
    (hk : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ k (u y'))
    (hku : ∀ c : ℂ, ∃ a, mvfderiv I₂ k (u y') (mfderiv 𝓘(ℝ, ℂ) I₂ u y' a) = c) :
    ∃ V : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ → OnePoint ℂ × OnePoint ℂ,
      ContMDiffAt I₂ I₂ ∞ (fun x ↦ V x y') (u y) ∧ V (u y) y' = u y' ∧
      ∀ᶠ x in 𝓝 (u y), V x y = x ∧ k (V x y') = k (u y') ∧
        ∃ f : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ), ⇑f = V x ∧
          Quotient.mk _ (f, y) ∈ bidegreeMarkedSphereModuli J m n := by
  obtain ⟨hsm, hhol, hm, hn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  let f : SmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) := ⟨⟨u, hsm⟩, hemb⟩
  have hdeg := (congrArg₂ (· * ·) hm hn).trans hmn
  have hh (c : ℂ × ℂ) : ∃ b, mvfderiv I₂ (extChartAt I₂ (u y)) (u y) b = c :=
    (isInvertible_mfderiv_extChartAt
      (mem_extChartAt_source (I := I₂) (u y))).bijective.surjective c
  -- The solutions `ξ` of the linearized equation take every pair of values `(ξ y, dk (ξ y'))`.
  obtain ⟨V, hV, hVs, hVu, -⟩ :=
    exists_contMDiffAt_isPseudoholomorphic_apply_eq_apply_eq (Fin 2 → ℂ) (u := f.toContMDiffMap)
    (n := ⊤) hhol
    (f.linearizedCauchyRiemannSmoothL_surjective_of_degree_mul_eq_zero hhol hdeg _) le_top
    (y₀ := y) (z₀ := y') (h := extChartAt I₂ (u y)) (k := k) contMDiffAt_extChartAt hk
    (exists_mem_ker_mvfderiv_eq_mvfderiv_eq (f := f) hhol hdeg hy hh hku)
  let τ : OnePoint ℂ × OnePoint ℂ → (ℂ × ℂ) × ℂ := fun x ↦ (extChartAt I₂ (u y) x, k (u y'))
  have hτs : ContMDiffAt I₂ 𝓘(ℝ, (ℂ × ℂ) × ℂ) ∞ τ (u y) :=
    contMDiffAt_extChartAt.prodMk_space contMDiffAt_const
  have hτ : Tendsto τ (𝓝 (u y)) (𝓝 (extChartAt I₂ (u y) (u y), k (u y'))) :=
    hτs.continuousAt.tendsto
  have hlim : Tendsto (fun t ↦ (⟨V t, (V t).contMDiff.continuous⟩ :
      C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) (𝓝 (extChartAt I₂ (u y) (u y), k (u y')))
      (𝓝 u.toContinuousMap) :=
    ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO ↦
      hK.eventually_forall_mem_of_tendsto_prod_nhds hO (fun x _ ↦ hVu x) hKO
  refine ⟨fun x ↦ V (τ x), (hVs y').comp (u y) hτs, ?_, ?_⟩
  · have h := (hVu y').mono_left (prod_mono (pure_le_nhds _) (pure_le_nhds _))
    rw [prod_pure_pure] at h
    exact tendsto_nhds_unique (tendsto_pure_nhds _ _) h
  · have hs := extChartAt_source_mem_nhds (I := I₂) (u y)
    filter_upwards [hτ.eventually hV, hs, hτ.eventually (hlim.eventually
      (eventually_exists_mk_mem hu)), ((hVu y).comp (hτ.prodMk tendsto_const_nhds)).eventually hs]
      with x hx hxs hxm hxs'
    obtain ⟨f', hf', hm'⟩ := hxm (V (τ x)).contMDiff hx.1
    exact ⟨(extChartAt I₂ (u y)).injOn hxs' hxs hx.2.1, hx.2.2, f', congrArg DFunLike.coe hf', hm'⟩

/-! ### The label of a leaf

In this section `v` is a sphere of one ruling class, and `p x` is the parameter of the point at
which the sphere of the other ruling class through `x` meets `v`. -/

/-- A plane in `ℂ × ℂ` in the kernel of a surjection onto `ℂ` is the kernel, by dimension. -/
private theorem range_eq_ker_of_injective_of_surjective {L : ℂ →L[ℝ] ℂ × ℂ} {M : ℂ × ℂ →L[ℝ] ℂ}
    (hL : Injective L) (hM : Surjective M) (h : ∀ a, M (L a) = 0) : L.range = M.ker := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact LinearMap.mem_ker.2 (h a)
  · have h₁ := LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL
    have h₂ := M.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hM, finrank_top, finrank_real_complex_prod,
      Complex.finrank_real_complex] at h₂
    rw [Complex.finrank_real_complex] at h₁
    exact h₁.trans (by omega)

/-- The function `p` assigns to `x` the parameter of a point of `v` which lies on a `J`-holomorphic
sphere of bidegree `(m, n)` through `x`. -/
private structure IsLeafLabel
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)) (m n : ℤ)
    (v : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) (p : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ) :
    Prop where
  exists_mem : ∀ x, ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x ∧ v (p x) ∈ range u

section Label

variable (hmn : m * n = 0) (hadd : m + n = 1)
  (hemb : ∀ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
  (hemb' : ∀ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J n m →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)

include hmn hadd hemb hemb'

/-- Two points on a sphere of each ruling class agree. -/
private theorem eq_of_mem_range (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m) {x y : OnePoint ℂ × OnePoint ℂ}
    (hxu : x ∈ range u) (hxv : x ∈ range v) (hyu : y ∈ range u) (hyv : y ∈ range v) : x = y :=
  (existsUnique_mem_range_inter_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hadd hu hv
    (hemb _ _ hu) (hemb' _ _ hv)).unique ⟨hxu, hxv⟩ ⟨hyu, hyv⟩

omit hadd hemb' in
/-- The point of `v` with parameter `p x` lies on every sphere through `x`. -/
private theorem IsLeafLabel.apply_mem_range {p : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ}
    (hp : IsLeafLabel J m n v p) (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    {x : OnePoint ℂ × OnePoint ℂ} (hx : x ∈ range u) : v (p x) ∈ range u := by
  obtain ⟨u', z', hu', rfl, hpx⟩ := hp.exists_mem x
  rwa [range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hu' hu (hemb _ _ hu') (hemb _ _ hu)
    ⟨u' z', mem_range_self z', hx⟩] at hpx

/-- If a sphere of bidegree `(m, n)` passes through every point, the leaves have labels on every
sphere `v` of bidegree `(n, m)`, since they meet `v`. -/
private theorem exists_isLeafLabel (hcov : ∀ x, ∃ (u : NonconstantMap (OnePoint ℂ)
      (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
      Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m) :
    ∃ p, IsLeafLabel J m n v p := by
  have h (x : OnePoint ℂ × OnePoint ℂ) : ∃ t, ∃ (u : NonconstantMap (OnePoint ℂ)
      (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
      Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x ∧ v t ∈ range u := by
    obtain ⟨u, z, hu, hx⟩ := hcov x
    obtain ⟨_, ⟨hyu, t, rfl⟩, -⟩ :=
      existsUnique_mem_range_inter_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hadd hu hv
        (hemb _ _ hu) (hemb' _ _ hv)
    exact ⟨t, u, z, hu, hx, hyu⟩
  choose p hp using h
  exact ⟨p, ⟨hp⟩⟩

variable (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m)
  {p : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ}

include hv

/-- The label of `x` is the parameter of the point at which any sphere through `x` meets `v`. -/
private theorem IsLeafLabel.eq_of_mem_range (hp : IsLeafLabel J m n v p)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) {x : OnePoint ℂ × OnePoint ℂ}
    (hx : x ∈ range u) {t : OnePoint ℂ} (ht : v t ∈ range u) : p x = t :=
  (hemb' _ _ hv).isEmbedding.injective (TauCeti.eq_of_mem_range hmn hadd hemb hemb' hu hv
    (hp.apply_mem_range hmn hemb hu hx) (mem_range_self _) ht (mem_range_self _))

/-- The label is smooth off `v`. -/
private theorem IsLeafLabel.contMDiffAt_of_notMem_range (hp : IsLeafLabel J m n v p)
    {x₀ : OnePoint ℂ × OnePoint ℂ} (hx₀ : x₀ ∉ range v) : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ p x₀ := by
  obtain ⟨u, y, hu, rfl, y', hy'⟩ := hp.exists_mem x₀
  have hy : y ≠ y' := fun h ↦ hx₀ ⟨p (u y), by rw [← hy', h]⟩
  obtain ⟨hvs, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
  have hve := hemb' _ _ hv
  -- A local defining function `k` of `v`. Its derivative is onto on the tangent plane of `u`.
  obtain ⟨S, hS, hx₁, k, hk, hkv, hkr⟩ := SmoothEmbedding.exists_contMDiffOn_eq_zero
    (⟨⟨v, hvs⟩, hve⟩ : SmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ))
    (P := ℂ) (by simp) (by rw [finrank_real_complex_prod, Complex.finrank_real_complex])
    (p (u y))
  change v (p (u y)) ∈ S at hx₁
  have hk0 : ∀ᶠ t in 𝓝 (p (u y)), (k ∘ v) t = 0 :=
    (hvs.continuous.continuousAt.eventually (hS.mem_nhds hx₁)).mono fun t ht ↦
      (hkv _ ht).1 (mem_range_self t)
  have hkS := hk.contMDiffAt (hS.mem_nhds hx₁)
  obtain ⟨V, hV, hV₀, hVev⟩ := exists_contMDiffAt_mk_mem hmn hy hu (hemb _ _ hu)
    (by rw [hy']; exact hkS) (exists_mvfderiv_mfderiv_eq_of_isCompl hy'
      (hkS.mdifferentiableAt (by simp)) (hvs.mdifferentiableAt (by simp)) (hkr _ hx₁) hk0
      (isCompl_range_mfderiv_of_mk_mem_bidegreeMarkedSphereModuli hmn hadd hu hv (hemb _ _ hu) hve
        hy'))
  -- The sphere `V x` through `x` meets `v` at the point `V x y'`, since `k` vanishes there.
  have hpV : ∀ᶠ x in 𝓝 (u y), v (p x) = V x y' := by
    filter_upwards [hVev, hV.continuousAt.eventually (hS.mem_nhds (by
    change V (u y) y' ∈ S; rwa [hV₀, hy']))]
      with x ⟨hx, hkx, f, hf, hfm⟩ hxS
    obtain ⟨t, ht⟩ := (hkv _ hxS).2 (by rw [hkx, hy']; exact hk0.self_of_nhds)
    change v t = V x y' at ht
    rw [hp.eq_of_mem_range hmn hadd hemb hemb' hv hfm ⟨y, by rw [hf, hx]⟩ (t := t)
      ⟨y', by rw [hf, ht]⟩, ht]
  -- So `p` is the composite of `x ↦ V x y'` with a local smooth left inverse of `v`.
  obtain ⟨U, W, r, hU, hxU, hW, hUW, hr, hrv⟩ :=
    (hve.isImmersion.isImmersionAt (p (u y))).exists_contMDiffOn_leftInverse
  have hpt : Tendsto p (𝓝 (u y)) (𝓝 (p (u y))) := by
    refine hve.isEmbedding.tendsto_nhds_iff.2 ?_
    have h := hV.continuousAt.tendsto
    rw [hV₀, hy'] at h
    exact h.congr' (hpV.mono fun x hx ↦ hx.symm)
  have hrV : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun x ↦ r (V x y')) (u y) :=
    ContMDiffAt.comp (g := r) (u y) (hr.contMDiffAt (hW.mem_nhds (by rw [hV₀, hy']; exact hUW hxU)))
      hV
  refine hrV.congr_of_eventuallyEq ?_
  filter_upwards [hpV, hpt.eventually (hU.mem_nhds hxU)] with x hx hxU'
  rw [← hx]
  exact (hrv hxU').symm

variable (hcov' : ∀ x, ∃ (v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ))
  (w : OnePoint ℂ), Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m ∧ v w = x)

include hcov'

/-- **The label of a leaf is smooth.** Off `v` this is
`TauCeti.IsLeafLabel.contMDiffAt_of_notMem_range`. The leaf through a point `x₀` of `v` also meets a
sphere `v₂` of the class of `v` which does not contain `x₀`, and `p = p ∘ v₂ ∘ p₂` for the label
`p₂` on `v₂`, where `p₂` is smooth at `x₀` and `p` is smooth at `v₂ (p₂ x₀)`. -/
private theorem IsLeafLabel.contMDiff (hp : IsLeafLabel J m n v p) :
    ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ p := by
  intro x₀
  by_cases hx₀ : x₀ ∈ range v
  swap
  · exact hp.contMDiffAt_of_notMem_range hmn hadd hemb hemb' hv hx₀
  obtain ⟨u, y, hu, rfl, -⟩ := hp.exists_mem x₀
  obtain ⟨y₂, hy₂⟩ := exists_ne y
  have hinj := (hemb _ _ hu).isEmbedding.injective
  obtain ⟨v₂, w₂, hv₂, hvw₂⟩ := hcov' (u y₂)
  obtain ⟨p₂, hp₂⟩ := exists_isLeafLabel hmn hadd hemb hemb'
    (fun x ↦ (hp.exists_mem x).imp fun _ ↦ Exists.imp fun _ h ↦ ⟨h.1, h.2.1⟩) hv₂
  have hyv₂ : u y ∉ range v₂ := fun h ↦ hy₂ <| hinj <|
    TauCeti.eq_of_mem_range hmn hadd hemb hemb' hu hv₂ (mem_range_self _) ⟨w₂, hvw₂⟩
      (mem_range_self _) h
  have hyv : v₂ (p₂ (u y)) ∉ range v := fun h ↦ by
    rw [hp₂.eq_of_mem_range hmn hadd hemb hemb' hv₂ hu (mem_range_self y) (t := w₂)
      ⟨y₂, hvw₂.symm⟩, hvw₂] at h
    exact hy₂ (hinj (TauCeti.eq_of_mem_range hmn hadd hemb hemb' hu hv (mem_range_self _) h
      (mem_range_self _) hx₀))
  have hcomp : p = p ∘ v₂ ∘ p₂ := funext fun x ↦ by
    obtain ⟨u', z', hu', rfl, hx⟩ := hp₂.exists_mem x
    exact (hp.eq_of_mem_range hmn hadd hemb hemb' hv hu' hx
      (hp.apply_mem_range hmn hemb hu' (mem_range_self z'))).symm
  rw [hcomp]
  exact (hp.contMDiffAt_of_notMem_range hmn hadd hemb hemb' hv hyv).comp (u y)
    ((mk_mem_bidegreeMarkedSphereModuli_iff.1 hv₂).1.contMDiffAt.comp (u y)
      (hp₂.contMDiffAt_of_notMem_range hmn hadd hemb hemb' hv₂ hyv₂))

/-- The label is a submersion: `t ↦ v₂ (p₂ (v t))` is a smooth section of it through a given point
`x`, where `v₂` is a sphere of the class of `v` through `x` and `p₂` is the label on `v₂`. -/
private theorem IsLeafLabel.surjective_mfderiv (hp : IsLeafLabel J m n v p)
    (x : OnePoint ℂ × OnePoint ℂ) :
    Surjective (mfderiv I₂ 𝓘(ℝ, ℂ) p x) := by
  obtain ⟨v₂, w₂, hv₂, rfl⟩ := hcov' x
  obtain ⟨p₂, hp₂⟩ := exists_isLeafLabel hmn hadd hemb hemb'
    (fun x ↦ (hp.exists_mem x).imp fun _ ↦ Exists.imp fun _ h ↦ ⟨h.1, h.2.1⟩) hv₂
  have hσ : ContMDiff 𝓘(ℝ, ℂ) I₂ ∞ (v₂ ∘ p₂ ∘ v) :=
    (mk_mem_bidegreeMarkedSphereModuli_iff.1 hv₂).1.comp
      ((hp₂.contMDiff hmn hadd hemb hemb' hv₂ hcov').comp
        (mk_mem_bidegreeMarkedSphereModuli_iff.1 hv).1)
  have hid : p ∘ (v₂ ∘ p₂ ∘ v) = id := funext fun t ↦ by
    obtain ⟨u, z, hu, hz, hx⟩ := hp₂.exists_mem (v t)
    exact hp.eq_of_mem_range hmn hadd hemb hemb' hv hu hx ⟨z, hz⟩
  have hx : (v₂ ∘ p₂ ∘ v) (p (v₂ w₂)) = v₂ w₂ := by
    obtain ⟨u, z, hu, hz, hx⟩ := hp.exists_mem (v₂ w₂)
    exact congrArg v₂ (hp₂.eq_of_mem_range hmn hadd hemb hemb' hv₂ hu hx ⟨z, hz⟩)
  have hd := mfderiv_comp (p (v₂ w₂))
    ((hp.contMDiff hmn hadd hemb hemb' hv hcov').mdifferentiable (by simp) _)
    (hσ.mdifferentiable (by simp) _)
  rw [hid, mfderiv_id] at hd
  intro c
  have h : mfderiv I₂ 𝓘(ℝ, ℂ) p ((v₂ ∘ p₂ ∘ v) (p (v₂ w₂)))
      (mfderiv 𝓘(ℝ, ℂ) I₂ (v₂ ∘ p₂ ∘ v) (p (v₂ w₂)) c) = c := (DFunLike.congr_fun hd c).symm
  rw [← hx]
  exact ⟨_, h⟩

/-- **The ruling spheres are the fibres of the label**, with tangent planes the kernels of its
derivative. -/
private theorem IsLeafLabel.isLeafParametrization (hp : IsLeafLabel J m n v p)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) (s : OnePoint ℂ) :
    IsLeafParametrization I₂ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p (p (u s)) u := by
  have hus := (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).1
  have hinj (s) : Injective (mfderiv 𝓘(ℝ, ℂ) I₂ u s) :=
    (hemb _ _ hu).isImmersion.mfderiv_injective (by simp) s
  have hconst (s' : OnePoint ℂ) : p (u s') = p (u s) :=
    hp.eq_of_mem_range hmn hadd hemb hemb' hv hu (mem_range_self s')
      (hp.apply_mem_range hmn hemb hu (mem_range_self s))
  refine ⟨hus, (hemb _ _ hu).isEmbedding.injective, Subset.antisymm ?_ fun x hx ↦ ?_, hinj,
    fun t ↦ ?_⟩
  · rintro _ ⟨s', rfl⟩
    exact hconst s'
  · -- The sphere through `x` contains the point `v (p x) = v (p (u s))` of `u`.
    obtain ⟨u', z', hu', rfl, hx'⟩ := hp.exists_mem x
    rw [mem_preimage, mem_singleton_iff] at hx
    rw [hx] at hx'
    rw [← range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hu' hu (hemb _ _ hu')
      (hemb _ _ hu) ⟨_, hx', hp.apply_mem_range hmn hemb hu (mem_range_self s)⟩]
    exact mem_range_self z'
  · -- The tangent plane lies in the kernel, and both have dimension two.
    have hd := mfderiv_comp t
      ((hp.contMDiff hmn hadd hemb hemb' hv hcov').mdifferentiable (by simp) _)
      (hus.mdifferentiable (by simp) t)
    rw [show p ∘ u = fun _ ↦ p (u s) from funext hconst, mfderiv_const] at hd
    exact range_eq_ker_of_injective_of_surjective (hinj t)
      (hp.surjective_mfderiv hmn hadd hemb hemb' hv hcov' (u t))
      fun a ↦ (DFunLike.congr_fun hd a).symm

/-- The labels of the two ruling classes on a sphere of the other class form a pair of transverse
rulings. -/
private theorem IsLeafLabel.isTransverseRulingPair (hp : IsLeafLabel J m n v p)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hcov : ∀ x, ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
      Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x)
    {q : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ} (hq : IsLeafLabel J n m u q) :
    IsTransverseRulingPair I₂ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q p := by
  have hmn' : n * m = 0 := by rwa [mul_comm]
  have hadd' : n + m = 1 := by rwa [add_comm]
  have hP {u' z'} (hu' : Quotient.mk _ (u', z') ∈ bidegreeMarkedSphereModuli J m n) (s) :=
    hp.isLeafParametrization hmn hadd hemb hemb' hv hcov' hu' s
  have hQ {v' w'} (hv' : Quotient.mk _ (v', w') ∈ bidegreeMarkedSphereModuli J n m) (s) :=
    hq.isLeafParametrization hmn' hadd' hemb' hemb hu hcov hv' s
  refine ⟨hq.contMDiff hmn' hadd' hemb' hemb hu hcov, hp.contMDiff hmn hadd hemb hemb' hv hcov',
    ⟨fun x y hxy ↦ ?_, fun ⟨c, d⟩ ↦ ?_⟩, fun x ξ hξq hξp ↦ ?_, ?_⟩
  · obtain ⟨hqx, hpx⟩ := Prod.mk.inj hxy
    obtain ⟨u', z', hu', rfl⟩ := hcov x
    obtain ⟨v', w', hv', hvw⟩ := hcov' (u' z')
    refine TauCeti.eq_of_mem_range hmn hadd hemb hemb' hu' hv' (mem_range_self z') ⟨w', hvw⟩ ?_ ?_
    · rw [(hP hu' z').range_eq]
      exact hpx.symm
    · rw [(hQ hv' w').range_eq, hvw]
      exact hqx.symm
  · obtain ⟨v', w', hv', hvw⟩ := hcov' (u c)
    obtain ⟨u', z', hu', huz⟩ := hcov (v d)
    obtain ⟨x, ⟨hxu, hxv⟩, -⟩ :=
      existsUnique_mem_range_inter_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hadd hu' hv'
        (hemb _ _ hu') (hemb' _ _ hv')
    exact ⟨x, Prod.ext (hq.eq_of_mem_range hmn' hadd' hemb' hemb hu hv' hxv ⟨w', hvw⟩)
      (hp.eq_of_mem_range hmn hadd hemb hemb' hv hu' hxu ⟨z', huz⟩)⟩
  · obtain ⟨u', z', hu', rfl⟩ := hcov x
    obtain ⟨v', w', hv', hvw⟩ := hcov' (u' z')
    have hc := isCompl_range_mfderiv_of_mk_mem_bidegreeMarkedSphereModuli hmn hadd hu' hv'
      (hemb _ _ hu') (hemb' _ _ hv') hvw.symm
    have h₁ := (SetLike.ext_iff.1 ((hP hu' z').range_mfderiv_eq z') ξ).2 hξp
    have hξq' : mfderiv I₂ 𝓘(ℝ, ℂ) q (v' w') (ξ : ℂ × ℂ) = 0 := by
      rw [hvw]
      exact hξq
    have h₂ := (SetLike.ext_iff.1 ((hQ hv' w').range_mfderiv_eq w') (ξ : ℂ × ℂ)).2 hξq'
    exact (Submodule.disjoint_def (R := ℝ) (M := ℂ × ℂ)).1 hc.disjoint ξ h₁ h₂
  · rw [finrank_real_complex_prod, Complex.finrank_real_complex]

/-- The fibres of the label are `J`-complex, since they are pseudoholomorphic spheres. -/
private theorem IsLeafLabel.hasComplexFibers (hp : IsLeafLabel J m n v p) :
    J.HasComplexFibers 𝓘(ℝ, ℂ) p :=
  hasComplexFibers_of_forall_exists fun x ↦ by
    obtain ⟨u, z, hu, hx, -⟩ := hp.exists_mem x
    exact ⟨.ofComplexManifold ℂ (OnePoint ℂ), u, _, z, hx,
      hp.isLeafParametrization hmn hadd hemb hemb' hv hcov' hu z,
      (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).2.1.isPseudoholomorphicAt z⟩

end Label

/-! ### The two rulings -/

/-- A sphere of a ruling class passes through every point, once one of them exists. -/
private theorem exists_mk_mem_apply_eq (hmn : m * n = 0) (hadd : m + n = 1)
    (hemb : ∀ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
      Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n →
        Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u) {a : ℝ}
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) (x : OnePoint ℂ × OnePoint ℂ) :
    ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
      Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x := by
  obtain ⟨⟨y, hy⟩, hyx⟩ := (isHomeomorph_domRestrict_eval_bidegreeMarkedSphereModuli hmn hemb hJ
    hadd ⟨_, hu⟩).surjective x
  induction y using Quotient.inductionOn with | h y =>
  exact ⟨y.1, y.2, hy, (MarkedUnparametrizedMap.eval_mk y.1 y.2).symm.trans hyx⟩

section Rulings

variable {a : ℝ}
  (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
  (hemb : ∀ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J 1 0 →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
  (hemb' : ∀ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J 0 1 →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
  (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J 1 0)
  (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J 0 1)

include hJ hemb hemb' hu hv

/-- **The pseudoholomorphic spheres of the ruling classes form two smooth transverse rulings.** Let
`J` be an almost complex structure on `S² × S²` tamed by the split form
`pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, let `u` and `v` be `J`-holomorphic spheres of bidegree `(1, 0)`
and `(0, 1)`, and suppose that all `J`-holomorphic spheres of these two bidegrees are embedded. Then
there is a pair of transverse rulings `q, p : S² × S² → S²` such that

* `q` is inverse to `u` along `u`, and `p` is inverse to `v` along `v`;
* the `J`-holomorphic spheres of bidegree `(1, 0)` are the leaves of `p`, and those of bidegree
  `(0, 1)` are the leaves of `q`;
* the leaves of both rulings are `J`-complex. -/
theorem exists_isTransverseRulingPair_of_mk_mem_bidegreeMarkedSphereModuli :
    ∃ q p : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ,
      IsTransverseRulingPair (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q p ∧
      (∀ s, q (u s) = s) ∧ (∀ t, p (v t) = t) ∧
      (∀ (f : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (y : OnePoint ℂ),
        Quotient.mk _ (f, y) ∈ bidegreeMarkedSphereModuli J 1 0 → ∀ s,
          IsLeafParametrization (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p (p (f s)) f) ∧
      (∀ (f : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (y : OnePoint ℂ),
        Quotient.mk _ (f, y) ∈ bidegreeMarkedSphereModuli J 0 1 → ∀ s,
          IsLeafParametrization (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q (q (f s)) f) ∧
      J.HasComplexFibers 𝓘(ℝ, ℂ) p ∧ J.HasComplexFibers 𝓘(ℝ, ℂ) q := by
  have h₁ : (1 : ℤ) * 0 = 0 := mul_zero 1
  have h₂ : (1 : ℤ) + 0 = 1 := add_zero 1
  have h₁' : (0 : ℤ) * 1 = 0 := zero_mul 1
  have h₂' : (0 : ℤ) + 1 = 1 := zero_add 1
  have hcov := exists_mk_mem_apply_eq h₁ h₂ hemb hJ hu
  have hcov' := exists_mk_mem_apply_eq h₁' h₂' hemb' hJ hv
  obtain ⟨p, hp⟩ := exists_isLeafLabel h₁ h₂ hemb hemb' hcov hv
  obtain ⟨q, hq⟩ := exists_isLeafLabel h₁' h₂' hemb' hemb hcov' hu
  refine ⟨q, p, hp.isTransverseRulingPair h₁ h₂ hemb hemb' hv hcov' hu hcov hq, fun s ↦ ?_,
    fun t ↦ ?_, fun f y hf ↦ hp.isLeafParametrization h₁ h₂ hemb hemb' hv hcov' hf,
    fun f y hf ↦ hq.isLeafParametrization h₁' h₂' hemb' hemb hu hcov hf,
    hp.hasComplexFibers h₁ h₂ hemb hemb' hv hcov', hq.hasComplexFibers h₁' h₂' hemb' hemb hu hcov⟩
  · obtain ⟨f, y, hf, hy⟩ := hcov' (u s)
    exact hq.eq_of_mem_range h₁' h₂' hemb' hemb hu hf ⟨y, hy⟩ ⟨y, hy⟩
  · obtain ⟨f, y, hf, hy⟩ := hcov (v t)
    exact hp.eq_of_mem_range h₁ h₂ hemb hemb' hv hf ⟨y, hy⟩ ⟨y, hy⟩

/-- **The product diffeomorphism by intersections.** Let `J` be an almost complex structure on
`S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, let `u` and `v` be
`J`-holomorphic spheres of bidegree `(1, 0)` and `(0, 1)`, and suppose that all `J`-holomorphic
spheres of these two bidegrees are embedded. Then sending `(s, t)` to the intersection point of the
sphere of bidegree `(1, 0)` through `v t` with the sphere of bidegree `(0, 1)` through `u s` is a
diffeomorphism of `S² × S²`. -/
theorem exists_diffeomorph_range_inter_range_eq_singleton_of_mk_mem :
    ∃ F : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
        (OnePoint ℂ × OnePoint ℂ),
      ∀ (s t : OnePoint ℂ) (f g : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ))
        (y y' : OnePoint ℂ), Quotient.mk _ (f, y) ∈ bidegreeMarkedSphereModuli J 1 0 →
        Quotient.mk _ (g, y') ∈ bidegreeMarkedSphereModuli J 0 1 → f y = v t → g y' = u s →
          range f ∩ range g = {F (s, t)} := by
  obtain ⟨q, p, h, -, -, hP, hQ, -, -⟩ :=
    exists_isTransverseRulingPair_of_mk_mem_bidegreeMarkedSphereModuli hJ hemb hemb' hu hv
  refine ⟨h.intersectionDiffeomorph (hP _ _ hu z) (hQ _ _ hv w),
    fun s t f g y y' hf hg hfy hgy ↦ ?_⟩
  rw [(hP _ _ hf y).range_eq, (hQ _ _ hg y').range_eq, hfy, hgy, inter_comm]
  exact h.preimage_inter_preimage_eq_singleton _ _ _ s t

/-- **Recognition of `S² × S²` from its pseudoholomorphic spheres.** Let `J` be an almost complex
structure on `S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, let `u` and `v`
be `J`-holomorphic spheres of bidegree `(1, 0)` and `(0, 1)`, and suppose that all `J`-holomorphic
spheres of these two bidegrees are embedded. Then every closed form `Ω` taming `J` is
symplectomorphic to the split form `pr₁^*(b • ω_FS) + pr₂^*(c • ω_FS)` for the areas `b = ∫ u^* Ω`
and `c = ∫ v^* Ω`, where the Fubini–Study form `ω_FS` has area one. -/
theorem exists_diffeomorph_mpullback_eq_prod_smul_fubiniStudyForm_of_mk_mem
    {Ω : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} (hΩc : Ω.IsClosed)
    (hΩ : Ω.Tames J) :
    ∃ G : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
        (OnePoint ℂ × OnePoint ℂ),
      SmoothForm.mpullback G G.contMDiff Ω =
        (integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback u (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).1 Ω).val •
            OnePoint.fubiniStudyForm).prod
        (integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (SmoothForm.mpullback v (mk_mem_bidegreeMarkedSphereModuli_iff.1 hv).1 Ω).val •
            OnePoint.fubiniStudyForm) := by
  obtain ⟨q, p, h, -, -, hP, hQ, hJp, hJq⟩ :=
    exists_isTransverseRulingPair_of_mk_mem_bidegreeMarkedSphereModuli hJ hemb hemb' hu hv
  exact h.exists_diffeomorph_mpullback_eq_prod_smul_fubiniStudyForm (hP _ _ hu z) (hQ _ _ hv w)
    hΩc hΩ hJp hJq (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).2.1
    (mk_mem_bidegreeMarkedSphereModuli_iff.1 hv).2.1

end Rulings

end TauCeti
