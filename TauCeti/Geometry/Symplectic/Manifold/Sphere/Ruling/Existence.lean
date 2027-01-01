/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Partition
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Manifold.Degree.Continuous
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Path
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Family
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Compactness
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Embedded
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Evaluation
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Regularity

/-!
# Existence and embeddedness of the ruling spheres of `S² × S²`

Let `S² = OnePoint ℂ` be the Riemann sphere, let `0 < a`, and let `J` be any almost complex
structure on `S² × S²` tamed by the equal-area split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`. This
file proves Gromov's theorem that through every point of `S² × S²` passes a `J`-holomorphic sphere
of each of the two ruling classes `A = [S² × pt]` and `B = [pt × S²]`
(`TauCeti.exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq_of_pos`), and that all `J`-holomorphic
spheres of these two classes are smoothly embedded
(`TauCeti.isSmoothEmbedding_of_mk_mem_bidegreeMarkedSphereModuli`). So the spheres of each class
partition `S² × S²` (`TauCeti.isPartition_setOf_range_mk_mem_bidegreeMarkedSphereModuli`).

The proof is a continuity argument, for both classes at the same time. The product structure `J₀` is
compatible with the split form, so the Cayley path joins it to `J` through tame structures
(`TauCeti.SmoothTwoForm.Compatible.cayleyPath`). Extend the path to a family `J_τ`, `τ ∈ ℂ`, which
does not depend on the imaginary part of `τ`, and let `P` be the set of those `τ` for which the
`J_τ`-holomorphic spheres of each of the two classes cover `S² × S²`.

* `0 ∈ P`: the `J₀`-holomorphic spheres of the two classes are the horizontal and the vertical
  leaves.
* `P` is closed, since the total space of the moduli spaces over a compact set of parameters is
  compact (`TauCeti.isCompact_setOf_mem_bidegreeMarkedSphereModuli`).
* `P` is open. Let `τ₀ ∈ P`. Since the spheres of each class cover `S² × S²`, the
  `J_{τ₀}`-holomorphic spheres of the other class are embedded
  (`TauCeti.isSmoothEmbedding_of_forall_exists_mk_mem_bidegreeMarkedSphereModuli`). By compactness,
  the `J_τ`-holomorphic spheres of the two classes are embedded for `τ` near `τ₀`. Further, embedded
  spheres of the two classes are regular for every almost complex structure, so there are
  `J_τ`-holomorphic spheres of the two classes for `τ` near `τ₀`. Spheres of a nonempty class of
  embedded spheres cover `S² × S²`
  (`TauCeti.exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq`).

So `P = ℂ`, and `J = J_1`. Embeddedness could also be deduced from the adjunction inequality for
singular curves. The argument here uses only the positivity of the local intersection numbers of a
critical curve with another curve.

The positivity of `a` is necessary for existence: if `a < 0`, then the split form tames `-J₀`, whose
pseudoholomorphic spheres have components of degree at most zero.

## Main results

* `TauCeti.exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq_of_pos`: for `0 < a`, a sphere of
  each ruling class passes through every point.
* `TauCeti.isSmoothEmbedding_of_mk_mem_bidegreeMarkedSphereModuli`: the spheres of the ruling
  classes are embedded.
* `TauCeti.isPartition_setOf_range_mk_mem_bidegreeMarkedSphereModuli`: the images of the spheres of
  a nonempty ruling class partition `S² × S²`.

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

attribute [local instance] boundaryless_prod_of_boundaryless isManifold_prod_chartedSpaceOfModelProd

/-- The real model of the four-manifold `S² × S²`. -/
local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)

/-- The split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` on `S² × S²`. -/
local notation "σ[" a "]" => SmoothTwoForm.prod (a • OnePoint.fubiniStudyForm)
  (a • OnePoint.fubiniStudyForm)

/-- The product complex structure on `S² × S²`. -/
local notation "J₀" => SmoothAlmostComplexStructure.prod (ofComplexManifold ℂ (OnePoint ℂ))
  (ofComplexManifold ℂ (OnePoint ℂ))

/-- The `J`-holomorphic spheres of bidegree `(m, n)` cover `S² × S²`. -/
private def Covers (J : SmoothAlmostComplexStructure I₂ (OnePoint ℂ × OnePoint ℂ)) (m n : ℤ) :
    Prop :=
  ∀ x, ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x

private theorem covers_iff {J : SmoothAlmostComplexStructure I₂ (OnePoint ℂ × OnePoint ℂ)}
    {m n : ℤ} : Covers J m n ↔
      ∀ x, ∃ y ∈ bidegreeMarkedSphereModuli J m n, MarkedUnparametrizedMap.eval y = x := by
  refine forall_congr' fun x ↦ ⟨fun ⟨u, z, hu, hz⟩ ↦
    ⟨_, hu, (MarkedUnparametrizedMap.eval_mk u z).trans hz⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  induction y using Quotient.inductionOn with | h y =>
  exact ⟨y.1, y.2, hy, (MarkedUnparametrizedMap.eval_mk y.1 y.2).symm.trans hyx⟩

/-! ### Families of almost complex structures -/

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  (J : ContMDiffAlmostComplexStructureFamily I₂ (OnePoint ℂ × OnePoint ℂ) 𝓘(ℝ, W) W ⊤)
  {m n : ℤ} {τ₀ : W}

/-- Regular spheres persist: if a ruling class contains an embedded `J_{τ₀}`-holomorphic sphere,
then it contains a `J_τ`-holomorphic sphere for every `τ` near `τ₀`. -/
private theorem eventually_nonempty_bidegreeMarkedSphereModuli (hmn : m * n = 0)
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli (J.freezeSmooth τ₀) m n)
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ u) :
    ∀ᶠ τ in 𝓝 τ₀, (bidegreeMarkedSphereModuli (J.freezeSmooth τ) m n).Nonempty := by
  have : Fact (finrank ℝ (ℂ × ℂ) = 2 * finrank ℂ (ℂ × ℂ)) := ⟨by simp⟩
  obtain ⟨hus, huh, hm, hn⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  let f : SmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) := ⟨⟨u, hus⟩, hemb⟩
  have hsurj := f.linearizedCauchyRiemannSmoothL_surjective_of_degree_mul_eq_zero huh
    ((congrArg₂ _ hm hn).trans hmn) (ℂ × ℂ)
  have hχ : 0 < eulerChar (OnePoint ℂ) := by
    simp [RiemannSurface.eulerChar_eq_two_of_genus_eq_zero RiemannSurface.genus_onePoint_complex]
  refine (f.eventually_exists_isPseudoholomorphic_freezeSmooth (ℂ × ℂ) J huh hχ hsurj).mono
    fun τ ⟨g, hg, hfg⟩ ↦ ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (OnePoint ℂ)
  let v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) :=
    ⟨g.toContinuousMap, x, y, g.isSmoothEmbedding_toFun.isEmbedding.injective.ne hxy⟩
  refine ⟨Quotient.mk _ (v, z), mk_mem_bidegreeMarkedSphereModuli_iff.2
    ⟨g.contMDiff, hg, ?_, ?_⟩⟩
  · exact (degree_eq_of_homotopic _ _ (contMDiff_fst.comp g.contMDiff) (contMDiff_fst.comp hus)
      ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hfg.symm)).trans hm
  · exact (degree_eq_of_homotopic _ _ (contMDiff_snd.comp g.contMDiff) (contMDiff_snd.comp hus)
      ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hfg.symm)).trans hn

variable {a : ℝ} (hJ : ∀ τ, (σ[a]).Tames (J.freezeSmooth τ)) (hadd : m + n = 1)

include hJ hadd

/-- The total space of the moduli spaces of a ruling class over a compact set is compact. -/
private theorem isCompact_total {K : Set W} (hK : IsCompact K) :
    IsCompact {q : W × MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) |
      q.1 ∈ K ∧ q.2 ∈ bidegreeMarkedSphereModuli (J.freezeSmooth q.1) m n} :=
  isCompact_setOf_mem_bidegreeMarkedSphereModuli isOpen_univ
    (fun x ↦ (J.contDiffOn_inChart_freezeSmooth x).of_le (by simp)) hK
    (subset_univ K) (fun τ _ ↦ hJ τ) hadd

/-- The parameters for which the spheres of a ruling class cover `S² × S²` form a closed set. -/
private theorem isClosed_setOf_covers : IsClosed {τ | Covers (J.freezeSmooth τ) m n} := by
  simp only [covers_iff, ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iff_frequently.2 fun τ₀ hτ₀ ↦ ?_
  -- Near `τ₀` the set is the projection of a closed subset of a compact total space.
  set K := Metric.closedBall τ₀ 1
  have hc := (((isCompact_total J hJ hadd (isCompact_closedBall τ₀ 1)).inter_right
    (isClosed_singleton (x := x) |>.preimage
      (MarkedUnparametrizedMap.continuous_eval.comp continuous_snd))).image
        continuous_fst).isClosed
  obtain ⟨⟨_, y⟩, ⟨⟨-, hy⟩, hyx⟩, rfl⟩ := isClosed_iff_frequently.1 hc τ₀
    ((hτ₀.and_eventually (Metric.closedBall_mem_nhds τ₀ one_pos)).mono
      fun τ ⟨⟨y, hy, hyx⟩, hτ⟩ ↦ ⟨(τ, y), ⟨⟨hτ, hy⟩, hyx⟩, rfl⟩)
  exact ⟨y, hy, hyx⟩

/-- If the `J_{τ₀}`-holomorphic spheres of a ruling class are embedded, then so are the
`J_τ`-holomorphic spheres of this class for `τ` near `τ₀`. -/
private theorem eventually_forall_isSmoothEmbedding
    (hemb : ∀ u z, Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli (J.freezeSmooth τ₀) m n →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ u) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ u z, Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli (J.freezeSmooth τ) m n →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ u := by
  have := Manifold.metrizableSpace I₂ (OnePoint ℂ × OnePoint ℂ)
  -- `G` is the set of pairs of `τ` and a marked sphere which is embedded if it is
  -- `J_τ`-holomorphic. It is a neighbourhood of every `J_{τ₀}`-holomorphic sphere.
  let G : Set (W × MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) :=
    {q | q.2 ∈ bidegreeMarkedSphereModuli (J.freezeSmooth q.1) m n →
      ∀ u z, Quotient.mk _ (u, z) = q.2 → Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I₂ ∞ u}
  have hG (x) (hx : x ∈ bidegreeMarkedSphereModuli (J.freezeSmooth τ₀) m n) :
      G ∈ 𝓝 (τ₀, x) := by
    induction x using Quotient.inductionOn with | h x =>
    obtain ⟨u, z⟩ := x
    have hc : Continuous fun q : W × (NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) ×
        OnePoint ℂ) ↦ (q.1, q.2.1.toContinuousMap) :=
      continuous_fst.prodMk
        (NonconstantMap.continuous_toContinuousMap.comp (continuous_fst.comp continuous_snd))
    have hopen := IsOpenMap.id (X := W) |>.prodMap (isOpenMap_quotient_mk'_mul
      (Γ := PSL(2, ℂ))
      (T := NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ) × OnePoint ℂ))
    refine mem_of_superset (hopen.image_mem_nhds (x := (τ₀, (u, z))) (hc.continuousAt.eventually
      (eventually_isSmoothEmbedding_of_isPseudoholomorphic_freezeSmooth J
        (u₀ := u.toContinuousMap) (hemb u z hx)))) ?_
    rintro _ ⟨⟨τ, v, w⟩, hv, rfl⟩ hmem u' z' hu'
    obtain ⟨hvs, hvh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hmem
    obtain ⟨g, hg⟩ := MarkedUnparametrizedMap.exists_coe_eq_comp_smul_of_mk_eq_mk hu'.symm
    rw [hg]
    exact isSmoothEmbedding_comp_diffeomorph (f := v)
      ⟨MulAction.toPerm g, contMDiff_const_smul g, contMDiff_const_smul g⁻¹⟩
      (hv (hvs.of_le (by simp)) hvh)
  -- Outside the interior of `G`, the total space over a ball projects to a closed set which does
  -- not contain `τ₀`.
  have hc := ((isCompact_total J hJ hadd (isCompact_closedBall τ₀ 1)).diff
    (isOpen_interior (s := G))).image continuous_fst
  have hτ₀ : τ₀ ∉ Prod.fst '' ({q : W × MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ)
      (OnePoint ℂ × OnePoint ℂ) | q.1 ∈ Metric.closedBall τ₀ 1 ∧
        q.2 ∈ bidegreeMarkedSphereModuli (J.freezeSmooth q.1) m n} \ interior G) := by
    rintro ⟨⟨_, x⟩, ⟨⟨-, hx⟩, hxG⟩, rfl⟩
    exact hxG (mem_interior_iff_mem_nhds.2 (hG x hx))
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hτ₀, Metric.closedBall_mem_nhds τ₀ one_pos]
    with τ hτ hτK u z hu
  by_contra hue
  exact hτ ⟨(τ, Quotient.mk _ (u, z)), ⟨⟨hτK, hu⟩, fun h ↦ hue (interior_subset h hu u z rfl)⟩, rfl⟩

/-- The covering of `S² × S²` by the spheres of a ruling class is an open condition, as long as the
spheres of the other ruling class cover `S² × S²` too. -/
private theorem eventually_covers (hmn : m * n = 0) (h : Covers (J.freezeSmooth τ₀) m n)
    (h' : Covers (J.freezeSmooth τ₀) n m) : ∀ᶠ τ in 𝓝 τ₀, Covers (J.freezeSmooth τ) m n := by
  have hemb (u z) (hu : Quotient.mk _ (u, z) ∈
      bidegreeMarkedSphereModuli (J.freezeSmooth τ₀) m n) :=
    isSmoothEmbedding_of_forall_exists_mk_mem_bidegreeMarkedSphereModuli (hJ τ₀) hmn hadd h' hu
  obtain ⟨u, z, hu, -⟩ := h (OnePoint.infty, OnePoint.infty)
  filter_upwards [eventually_nonempty_bidegreeMarkedSphereModuli J hmn hu (hemb u z hu),
    eventually_forall_isSmoothEmbedding J hJ hadd hemb] with τ hne hτ
  exact exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq hmn hτ (hJ τ) hadd hne

/-- If the spheres of both ruling classes cover `S² × S²` for one parameter, then they do for every
parameter. -/
private theorem covers_of_covers (hmn : m * n = 0) (h : Covers (J.freezeSmooth τ₀) m n)
    (h' : Covers (J.freezeSmooth τ₀) n m) (τ : W) : Covers (J.freezeSmooth τ) m n := by
  have hmn' : n * m = 0 := (mul_comm n m).trans hmn
  have hadd' : n + m = 1 := (add_comm n m).trans hadd
  have hP : IsClopen {τ | Covers (J.freezeSmooth τ) m n ∧ Covers (J.freezeSmooth τ) n m} :=
    ⟨(isClosed_setOf_covers J hJ hadd).inter (isClosed_setOf_covers J hJ hadd'),
      isOpen_iff_mem_nhds.2 fun τ₁ h₁ ↦ (eventually_covers J hJ hadd hmn h₁.1 h₁.2).and
        (eventually_covers J hJ hadd' hmn' h₁.2 h₁.1)⟩
  exact (hP.eq_univ ⟨τ₀, h, h'⟩ ▸ mem_univ τ : τ ∈ {τ | _ ∧ _}).1

end Family

/-! ### Arbitrary tame structures -/

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {a : ℝ} {m n : ℤ}

/-- **Gromov's theorem on the rulings of `S² × S²`.** Let `J` be any almost complex structure on
`S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` with `0 < a`, and let `(m, n)`
be `(1, 0)` or `(0, 1)`. Then through every point of `S² × S²` passes a `J`-holomorphic sphere of
bidegree `(m, n)`. -/
theorem exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq_of_pos (ha : 0 < a)
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    (hmn : m * n = 0) (hadd : m + n = 1) (x : OnePoint ℂ × OnePoint ℂ) :
    ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
      Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ u z = x := by
  have hc : (σ[a]).Compatible J₀ := compatible_prod (OnePoint.compatible_fubiniStudyForm.smul ha)
    (OnePoint.compatible_fubiniStudyForm.smul ha)
  -- The Cayley path from `J₀` to `J`, as a family over `ℂ`.
  let 𝒥 : ContMDiffAlmostComplexStructureFamily I₂ (OnePoint ℂ × OnePoint ℂ) 𝓘(ℝ) ℝ ⊤ :=
    .ofContMDiff (fun q ↦ (hc.cayleyPath hJ q.1).toEndomorphism q.2) (hc.contMDiff_cayleyPath hJ)
      fun q v ↦ (hc.cayleyPath hJ q.1).apply_apply q.2 v
  let ρ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ), ℝ⟯ := ⟨Complex.re, Complex.reCLM.contDiff.contMDiff⟩
  have h𝒥 (τ : ℂ) : (𝒥.comp ρ).freezeSmooth τ = hc.cayleyPath hJ τ.re :=
    SmoothAlmostComplexStructure.toEndomorphism_injective <| by
      ext x : 1
      rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism, 𝒥.freeze_comp,
        𝒥.freeze_toEndomorphism_apply]
      exact ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ _
  have h0 : (𝒥.comp ρ).freezeSmooth 0 = J₀ :=
    (h𝒥 0).trans (hc.cayleyPath_of_nonpos hJ Complex.zero_re.le)
  have h1 : (𝒥.comp ρ).freezeSmooth 1 = J :=
    (h𝒥 1).trans (hc.cayleyPath_of_one_le hJ Complex.one_re.ge)
  have hA : Covers J₀ 1 0 := covers_iff.2 fun x ↦
    have ⟨y, hy⟩ := bidegreeMarkedSphereModuliOneZeroHomeomorph.surjective x
    ⟨y, y.property, (bidegreeMarkedSphereModuliOneZeroHomeomorph_apply y).symm.trans hy⟩
  have hB : Covers J₀ 0 1 := covers_iff.2 fun x ↦
    have ⟨y, hy⟩ := bidegreeMarkedSphereModuliZeroOneHomeomorph.surjective x
    ⟨y, y.property, (bidegreeMarkedSphereModuliZeroOneHomeomorph_apply y).symm.trans hy⟩
  have key (h : Covers J₀ m n) (h' : Covers J₀ n m) : Covers J m n :=
    h1 ▸ covers_of_covers (𝒥.comp ρ) (fun τ ↦ h𝒥 τ ▸ hc.tames_cayleyPath hJ _) hadd hmn
      (τ₀ := 0) (h0 ▸ h) (h0 ▸ h') 1
  rcases mul_eq_zero.1 hmn with rfl | rfl
  · obtain rfl : n = 1 := by omega
    exact key hB hA x
  · obtain rfl : m = 1 := by omega
    exact key hA hB x

/-- **The ruling spheres of `S² × S²` are embedded.** Let `J` be any almost complex structure on
`S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let `(m, n)` be `(1, 0)`
or `(0, 1)`. Then every `J`-holomorphic sphere of bidegree `(m, n)` is a smooth embedding. -/
theorem isSmoothEmbedding_of_mk_mem_bidegreeMarkedSphereModuli
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    (hmn : m * n = 0) (hadd : m + n = 1)
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u :=
  isSmoothEmbedding_of_forall_exists_mk_mem_bidegreeMarkedSphereModuli hJ hmn hadd
    (exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq_of_pos
      (by simpa only [hadd, Int.cast_one, one_mul] using
        pos_of_mk_mem_bidegreeMarkedSphereModuli hJ hu) hJ ((mul_comm n m).trans hmn)
      ((add_comm n m).trans hadd)) hu

/-- **The spheres of a ruling class partition `S² × S²`.** Let `J` be an almost complex structure on
`S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let `(m, n)` be `(1, 0)`
or `(0, 1)`. If there is a `J`-holomorphic sphere of bidegree `(m, n)`, as is the case for `0 < a`,
then through each point of `S² × S²` passes the image of exactly one of them. -/
theorem isPartition_setOf_range_mk_mem_bidegreeMarkedSphereModuli
    (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
    (hmn : m * n = 0) (hadd : m + n = 1) (hne : (bidegreeMarkedSphereModuli J m n).Nonempty) :
    Setoid.IsPartition {L : Set (OnePoint ℂ × OnePoint ℂ) |
      ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
        Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ∧ range u = L} := by
  have hemb (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ) :=
    isSmoothEmbedding_of_mk_mem_bidegreeMarkedSphereModuli (u := u) (z := z) hJ hmn hadd
  refine ⟨fun ⟨u, _, _, h⟩ ↦ (range_nonempty u).ne_empty h, fun p ↦ ?_⟩
  obtain ⟨u, z, hx, hzp⟩ := exists_mk_mem_bidegreeMarkedSphereModuli_apply_eq hmn hemb hJ hadd hne p
  have hp : p ∈ range u := ⟨z, hzp⟩
  refine ⟨range u, ⟨⟨u, z, hx, rfl⟩, hp⟩, ?_⟩
  rintro _ ⟨⟨v, w, hv, rfl⟩, hpv⟩
  exact range_eq_range_of_mk_mem_bidegreeMarkedSphereModuli hmn hv hx (hemb _ _ hv) (hemb _ _ hx)
    ⟨p, hpv, hp⟩

end TauCeti
