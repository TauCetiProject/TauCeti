/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Differential
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Section
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.FiberBundle.LocallyCompact
public import TauCeti.Topology.FiberBundle.Separation
public import Mathlib.Geometry.Manifold.Metrizable
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Neighborhood

/-!
# Smooth normal-exponential coordinates

Assume the source is boundaryless and the ambient manifold is Hausdorff and boundaryless.
For `1 ≤ m ≤ ∞`, a `C^(m + 1)` embedding into an ambient manifold with a `C^(m + 2)` atlas and a
`C^(m + 1)` metric has a `C^m` normal exponential that is locally invertible at each zero normal
vector. If the source is nonempty and the ambient manifold is second countable,
the local inverses assemble to a single `C^m` inverse on an
open neighbourhood of the entire zero section. The ambient neighbourhood can be kept inside
any prescribed open neighbourhood of the embedded image. Neither compactness nor closedness
of the image nor a global normal framing is required.

With smooth data, radial compression identifies the whole intrinsic normal bundle with an open
ambient neighbourhood, fixing its zero section. An auxiliary smooth fibre metric is chosen only
for compression; the normal exponential uses the given ambient Riemannian metric. Since the
compression is `v ↦ r(x) (1 + ‖v‖²)^(-1/2) v` and the differential of the normal exponential at
a zero vector is the identity on normal classes, the differential of the resulting diffeomorphism
at the zero vector over `x` sends a vertical vector `v` to a vector of normal class `r(x) v`, with
`r(x) > 0` (`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_riemannian_subset`).

The construction uses the previously computed invertible differential of the normal exponential,
and `IsLocalDiffeomorphOn.exists_partialDiffeomorph_near_section` for global injectivity and
smoothness of the inverse.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 4, Theorem 6.3.
-/

public noncomputable section

open Bundle Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold Bundle

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section

variable {n m : ℕ∞ω} [ENat.LEInfty m] [IsManifold I (m + 1) M]
  [IsManifold J 3 N] [IsManifold J (m + 2) N]
  [IsContMDiffRiemannianBundle J 2 V (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J (m + 1) V (fun y : N ↦ TangentSpace J y)]

/-- The normal exponential is a `C^m` local diffeomorphism at every zero normal vector,
for a `C^n` embedding with `1 ≤ m` and `m + 1 ≤ n`, a `C^(m + 2)` atlas and a `C^(m + 1)` metric. -/
theorem isLocalDiffeomorphAt_normalExp_zeroSection
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm1 : 1 ≤ m)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) (x : M) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, P)) J m (f.normalExp (P := P) hn)
      (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have h2m : (1 : ℕ∞ω) + 1 ≤ m + 1 := by gcongr
  have : IsManifold I (1 + 1) M := .of_le (n := m + 1) h2m
  have : IsManifold J (m + 1) N := .of_le (n := m + 2) (by gcongr; norm_num)
  have : IsManifold J m N := .of_le (n := m + 1) le_self_add
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  have : IsManifold I m M := .of_le (n := m + 1) le_self_add
  obtain ⟨e, he⟩ := f.isInvertible_mfderiv_normalExp_zeroSection hn
    (h2m.trans hm) hdim x
  exact isLocalDiffeomorphAt_of_mfderiv_eq (f.contMDiffOn_normalExp hn hm hdim)
    (f.isOpen_normalExpDomain hn hdim) (f.zeroSection_mem_normalExpDomain hn x)
    BoundarylessManifold.isInteriorPoint hm1 he

/-- Normal exponential coordinates around an entire embedded submanifold have a single `C^m`
inverse. Their source lies in the natural exponential domain, contains the whole zero section,
and their target lies inside the prescribed open neighbourhood of the image.
Nonemptiness is used only for values of the partial inverse outside its target. -/
theorem exists_partialDiffeomorph_normalExp_subset_of_le [SecondCountableTopology N] [Nonempty M]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm1 : 1 ≤ m)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, P)) J
        (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) N m,
      (∀ x, zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x ∈ Φ.source) ∧
      Φ.source ⊆ f.normalExpDomain hn ∧ Φ.target ⊆ O ∧
      Φ.target = f.normalExp hn '' Φ.source ∧ ⇑Φ = f.normalExp hn := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have : T2Space M := f.isEmbedding.t2Space
  have hcore : f.normalExp (P := P) hn ∘ zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) =
      f :=
    funext (f.normalExp_zeroSection hn)
  exact exists_partialDiffeomorph_near_zeroSection_of_isLocalDiffeomorphAt
    (f.isLocalDiffeomorphAt_normalExp_zeroSection hn hm hm1 hdim)
    (f.isOpen_normalExpDomain hn hdim) (f.zeroSection_mem_normalExpDomain hn) hO
    (by rwa [hcore]) (by rw [hcore]; exact f.isEmbedding.isInducing)

end

variable [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-- In a smooth ambient manifold with smooth metric, a `C^n` embedding admits
`C^m` normal coordinates for every `1 ≤ m` with `m + 1 ≤ n`. -/
theorem exists_partialDiffeomorph_normalExp_subset {n m : ℕ∞ω} [ENat.LEInfty m]
    [IsManifold I (m + 1) M] [SecondCountableTopology N] [Nonempty M]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm1 : 1 ≤ m)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, P)) J
        (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) N m,
      (∀ x, zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x ∈ Φ.source) ∧
      Φ.source ⊆ f.normalExpDomain hn ∧ Φ.target ⊆ O ∧
      Φ.target = f.normalExp hn '' Φ.source ∧ ⇑Φ = f.normalExp hn := by
  lift m to ℕ∞ using ne_top_of_le_ne_top WithTop.coe_ne_top ENat.LEInfty.out
  have : IsManifold J ((m : ℕ∞ω) + 2) N := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J ((m : ℕ∞ω) + 1) V (fun y : N ↦ TangentSpace J y) :=
    .of_le (n := ∞) (by simp)
  exact f.exists_partialDiffeomorph_normalExp_subset_of_le hn hm hm1 hdim hO hfO

omit [I.Boundaryless] [J.Boundaryless] [T2Space N] in
/-- The radial compression step of the Riemannian tubular neighbourhood theorem: a partial
diffeomorphism extending the normal exponential on a neighbourhood of the zero section, with
target in `O`, is precomposed with a fibrewise radial compression to give a diffeomorphism
of the whole normal bundle onto an open subset of `O`. On each normal line the resulting map
is the normal exponential after a reparametrization with positive derivative at zero. -/
private theorem exists_diffeomorph_normalBundle_of_partialDiffeomorph
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) {O : Set N} :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    ∀ Ψ : PartialDiffeomorph (I.prod 𝓘(ℝ, P)) J
        (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) N ∞,
      (∀ x, zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x ∈ Ψ.source) → Ψ.target ⊆ O →
      ⇑Ψ = f.normalExp hn →
      ∃ W : TopologicalSpace.Opens N, (W : Set N) ⊆ O ∧
        ∃ Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W,
          (∀ x, (Φ (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) : N) = f x) ∧
          ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (v : f.isImmersion.NormalSpace x hn),
            ∃ s : ℝ → ℝ, HasDerivAt s (c x) 0 ∧ s 0 = 0 ∧ ∀ t : ℝ,
              (Φ ⟨x, t • v⟩ : N) = f.normalExp (P := P) hn ⟨x, s t • v⟩ := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro Ψ hzero htarget hΨ
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  -- A smooth auxiliary metric provides fibrewise radial compression, without changing
  -- the quotient topology or the complementary-coordinate atlas of the normal bundle.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := P)
    (E := fun x ↦ f.isImmersion.NormalSpace x hn)
  -- Name the family so instance search can infer it before selecting a particular fibre.
  let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let : RiemannianBundle ν := ⟨g.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (ν x) := fun x => inferInstance
  let : ∀ x, InnerProductSpace ℝ (ν x) := fun x => inferInstance
  let : IsContMDiffRiemannianBundle I ∞ P ν := Bundle.instIsContMDiffRiemannianBundle g
  obtain ⟨W₀, hW₀, Φ₀, -, hzero₀, r, hr, hΦ₀⟩ := TauCeti.exists_diffeomorph_subset_zeroSection
    (I := I) (n := ⊤) (F := P) (V := ν) Ψ.open_source hzero
  -- Restrict the partial diffeomorphism to the compressed bundle, then compose with Φ₀.
  obtain ⟨W, e, he⟩ := Ψ.exists_diffeomorph_opens_comp_eq
    (Diffeomorph.refl (I.prod 𝓘(ℝ, P)) W₀ ∞) le_rfl (fun z ↦ hW₀ z.property)
  let Φ := Φ₀.trans e
  have he' (z : W₀) : (e z : N) = Ψ z := congrFun he z
  have hΦ (p : TotalSpace P ν) : (Φ p : N) = f.normalExp hn (Φ₀ p).val :=
    (he' (Φ₀ p)).trans (congrFun hΨ _)
  refine ⟨W, ?_, Φ, fun x ↦ ?_, r, hr, fun x v ↦ ?_⟩
  · intro y hy
    obtain ⟨z, hz⟩ := e.surjective ⟨y, hy⟩
    have hy' : Ψ z = y := (he' z).symm.trans (congrArg Subtype.val hz)
    rw [← hy']
    exact htarget (Ψ.map_source (hW₀ z.property))
  · rw [hΦ, hzero₀, f.normalExp_zeroSection]
  -- Along the line through `v`, `Φ` is the normal exponential of the line reparametrized by
  -- `s(t) = r x (1 + ‖t v‖²)^(-1/2) t`, with `s' 0 = r x`.
  have hd : HasDerivAt (fun t : ℝ ↦ r x * (Real.sqrt (1 + ‖t • v‖ ^ 2))⁻¹ * t) (r x) 0 := by
    have hg : DifferentiableAt ℝ (fun t : ℝ ↦ r x * (Real.sqrt (1 + ‖t • v‖ ^ 2))⁻¹) 0 := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      fun_prop (disch := positivity)
    exact (hg.hasDerivAt.mul (hasDerivAt_id' (0 : ℝ))).congr_deriv (by simp)
  refine ⟨_, hd, by simp, fun t ↦ ?_⟩
  rw [hΦ, hΦ₀, smul_smul, smul_smul]

/-- **Smooth Riemannian tubular neighbourhood theorem.** The entire intrinsic normal bundle
of a smooth embedding is diffeomorphic to an open neighbourhood inside any prescribed open
neighbourhood of its image. The zero section is sent to the original embedding, and along the
zero section the differential of the diffeomorphism sends a vertical vector `v` over `x` to a
tangent vector of normal class `c x • v`, for a positive function `c`: the diffeomorphism
preserves every orientation of the normal bundle. Neither compactness nor closedness of the
embedded image nor completeness of the ambient metric is required. -/
theorem exists_diffeomorph_normalBundle_riemannian_subset
    [IsManifold I ∞ M] [SecondCountableTopology N]
    (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ W : TopologicalSpace.Opens N, (W : Set N) ⊆ O ∧
      ∃ Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W,
        (∀ x, (Φ (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) : N) = f x) ∧
        ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (v : f.isImmersion.NormalSpace x hn),
          f.isImmersion.normalClass x hn
            (mfderiv (I.prod 𝓘(ℝ, P)) J (fun p ↦ (Φ p : N))
              (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
              ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v))) = c x • v := by
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  cases isEmpty_or_nonempty M with
  | inl hM =>
    let W : TopologicalSpace.Opens N := ⊥
    have : IsEmpty (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :=
        ⟨fun p => hM.false p.proj⟩
    have : IsEmpty W := ⟨fun y => y.property⟩
    let Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W :=
      { Equiv.equivOfIsEmpty _ _ with
        contMDiff_toFun := fun p => (hM.false p.proj).elim
        contMDiff_invFun := fun y => (IsEmpty.false y).elim }
    exact ⟨W, empty_subset O, Φ, fun x => (hM.false x).elim, fun _ ↦ 1, fun _ ↦ one_pos,
      fun x => (hM.false x).elim⟩
  | inr hM =>
    let := hM
    have : T2Space M := f.isEmbedding.t2Space
    have : SecondCountableTopology M := f.isEmbedding.isInducing.secondCountableTopology
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    obtain ⟨Ψ, hzero, -, htarget, -, hΨ⟩ :=
      f.exists_partialDiffeomorph_normalExp_subset (m := ∞) hn (by simp) (by simp) hdim hO hfO
    obtain ⟨W, hW, Φ, hΦ, r, hr, hline⟩ :=
      f.exists_diffeomorph_normalBundle_of_partialDiffeomorph hdim Ψ hzero htarget hΨ
    refine ⟨W, hW, Φ, hΦ, r, hr, fun x v ↦ ?_⟩
    obtain ⟨s, hs, hs₀, hΦs⟩ := hline x v
    have : IsManifold I (1 + 1) M := .of_le (n := ∞) (by norm_cast)
    exact f.normalClass_mfderiv_zeroSection_of_apply_smul_eq hn (by norm_cast) hdim x v
      ((contMDiff_subtypeVal.comp Φ.contMDiff).mdifferentiableAt (by simp)) hs hs₀ hΦs

end TauCeti.SmoothEmbedding
