/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian

/-!
# Smoothness of the normal exponential

For a boundaryless Hausdorff ambient manifold with a C³ atlas and a C² metric, the natural
domain of the normal exponential is open in the intrinsic normal bundle. A C² embedding gives
a C¹ normal exponential at the zero section. With smooth data the normal exponential is smooth
throughout its domain. In each case the base point and normal vector vary together.

`TauCeti.SmoothEmbedding.contMDiffOn_normalExp_of_contMDiffOn_riemannianExp` transports
joint regularity of the exponential to the normal bundle at any order allowed by the embedding
and metric. This composition works even on a manifold with boundary.

These are the regularity inputs to the inverse function theorem in the construction of tubular
neighbourhoods. They do not assert injectivity or the existence of a tubular diffeomorphism.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 4, Theorem 6.3.
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [J.Boundaryless] [T2Space N] {n : ℕ∞ω}
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable [IsManifold J 3 N]
  [IsContMDiffRiemannianBundle J 2 V (fun y : N ↦ TangentSpace J y)] in
/-- The natural normal-exponential domain is open in the total intrinsic normal bundle. -/
theorem isOpen_normalExpDomain [IsManifold I 1 M]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    letI := f.normalSpaceFiberBundle hn hdim
    IsOpen (f.normalExpDomain (P := P) hn) := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : IsManifold J (0 + 1) N := by simpa using (inferInstance : IsManifold J 1 N)
  let := f.normalSpaceFiberBundle hn hdim
  convert (Manifold.isOpen_setOfPred_mem_expDomain (I := J) (M := N)).preimage
    (f.contMDiff_normalRepresentative (m := 0) hn
      (by simpa using ENat.one_le_iff_ne_zero_withTop.mpr hn) hdim).continuous using 1
  ext p
  exact f.mem_normalExpDomain hn p

omit [J.Boundaryless] [T2Space N] in
/-- Compose a Cᵐ exponential with the Cᵐ orthogonal normal representative. The regularity
of the exponential is only required on its natural domain in the tangent bundle. -/
theorem contMDiffOn_normalExp_of_contMDiffOn_riemannianExp {m : ℕ∞ω}
    [IsManifold I (m + 1) M] [IsManifold J 2 N] [IsManifold J (m + 1) N]
    [IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J m V (fun y : N ↦ TangentSpace J y)]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (he : ContMDiffOn J.tangent J m
      (fun z : TangentBundle J N ↦ Manifold.riemannianExp J N z.proj z.snd)
      {z | z.snd ∈ Manifold.expDomain J N z.proj}) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiffOn (I.prod 𝓘(ℝ, P)) J m (f.normalExp (P := P) hn)
      (f.normalExpDomain (P := P) hn) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  exact (he.comp (f.contMDiff_normalRepresentative (m := m) hn hm hdim).contMDiffOn
    (fun p hp ↦ (f.mem_normalExpDomain hn p).mp hp)).congr fun p _ ↦ f.normalExp_apply hn p

variable [IsManifold J 3 N]
  [IsContMDiffRiemannianBundle J 2 V (fun y : N ↦ TangentSpace J y)] in
/-- The normal exponential of a C² embedding is C¹ at the zero section for
a C² metric on a C³ ambient manifold. -/
theorem contMDiffAt_one_normalExp_zeroSection [IsManifold I (1 + 1) M]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (h2 : 1 + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) (x : M) :
    haveI : IsManifold I 1 M := .of_le (n := 1 + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiffAt (I.prod 𝓘(ℝ, P)) J 1 (f.normalExp (P := P) hn)
      (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) := by
  have : IsManifold I 1 M := .of_le (n := 1 + 1) le_add_self
  have : IsManifold J (1 + 1) N := .of_le (n := 3) (by norm_num)
  let := f.normalSpaceFiberBundle hn hdim
  exact (f.contMDiffOn_normalExp_of_contMDiffOn_riemannianExp hn h2 hdim
    Manifold.contMDiffOn_one_riemannianExp_tangentBundle).contMDiffAt
      ((f.isOpen_normalExpDomain hn hdim).mem_nhds (f.zeroSection_mem_normalExpDomain hn x))

variable [IsManifold J 3 N]
  [IsContMDiffRiemannianBundle J 2 V (fun y : N ↦ TangentSpace J y)]

/-- For `m ≥ 1`, a `C^(m + 2)` atlas and `C^(m + 1)` metric give a `C^m` normal exponential on
the natural open domain for a `C^n` embedding with `m + 1 ≤ n`. Continuity uses C³ and C². -/
theorem contMDiffOn_normalExp {m : ℕ∞ω} [ENat.LEInfty m] [IsManifold I (m + 1) M]
    [IsManifold J (m + 2) N]
    [IsContMDiffRiemannianBundle J (m + 1) V (fun y : N ↦ TangentSpace J y)]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiffOn (I.prod 𝓘(ℝ, P)) J m (f.normalExp (P := P) hn)
      (f.normalExpDomain (P := P) hn) := by
  have : IsManifold J (m + 1) N := .of_le (n := m + 2) (by gcongr; norm_num)
  have : IsContMDiffRiemannianBundle J m V (fun y : N ↦ TangentSpace J y) :=
    .of_le (n := m + 1) le_self_add
  refine f.contMDiffOn_normalExp_of_contMDiffOn_riemannianExp hn hm hdim ?_
  lift m to ℕ∞ using ne_top_of_le_ne_top WithTop.coe_ne_top ENat.LEInfty.out
  by_cases hm1 : 1 ≤ m
  · exact Manifold.contMDiffOn_riemannianExp_tangentBundle_of_le
      (m := (m : ℕ∞ω) + 2) (k := (m : ℕ∞ω) + 1) hm1 le_rfl le_rfl
  · exact Manifold.contMDiffOn_one_riemannianExp_tangentBundle.of_le
      (by exact_mod_cast (le_of_not_ge hm1))

end TauCeti.SmoothEmbedding
