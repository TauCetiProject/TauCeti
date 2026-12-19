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

The normal exponential of an embedding into a Riemannian manifold is a local diffeomorphism
at every zero normal vector. These local inverses assemble to a single smooth inverse on an
open neighbourhood of the entire zero section. The ambient neighbourhood can be kept inside
any prescribed open neighbourhood of the embedded image. Neither compactness nor closedness
of the image nor a global normal framing is required.

Smooth radial compression also identifies the whole intrinsic normal bundle with an open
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

open Bundle Manifold Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Bundle

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {n m : ℕ∞ω} [ENat.LEInfty m] [IsManifold I (m + 1) M]

/-- The normal exponential is a `C^m` local diffeomorphism at every zero normal vector,
for a `C^n` embedding with `1 ≤ m` and `m + 1 ≤ n`. -/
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
  have hminfty : m + 1 ≤ ∞ := by
    lift m to ℕ∞ using ne_top_of_le_ne_top WithTop.coe_ne_top ENat.LEInfty.out
    exact_mod_cast le_top
  have : IsManifold J (m + 1) N := .of_le (n := ∞) hminfty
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
theorem exists_partialDiffeomorph_normalExp_subset [SecondCountableTopology N] [Nonempty M]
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

omit [ENat.LEInfty m] [IsManifold I (m + 1) M] [I.Boundaryless] in
/-- **The normal class of a differential along a reparametrized normal line.** Let `T` be a map of
the normal bundle, differentiable at the zero vector over `x`, which along the line through a
normal vector `v` is the normal exponential of the reparametrized line, `T (t v) = exp (s(t) v)`,
with `s 0 = 0` and `s' 0 = c`. Then the differential of `T` at the zero vector sends the vertical
vector `v` to a vector with normal class `c • v`. -/
private theorem normalClass_mfderiv_zeroSection_of_apply_smul_eq [IsManifold I ∞ M]
    (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) (x : M) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ (v : f.isImmersion.NormalSpace x hn)
      {T : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) → N} {s : ℝ → ℝ} {c : ℝ},
      MDifferentiableAt (I.prod 𝓘(ℝ, P)) J T
        (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) →
      HasDerivAt s c 0 → s 0 = 0 →
      (∀ t : ℝ, T ⟨x, t • v⟩ = f.normalExp (P := P) hn ⟨x, s t • v⟩) →
      f.isImmersion.normalClass x hn
        (mfderiv (I.prod 𝓘(ℝ, P)) J T
          (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
          ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v))) = c • v := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro v T s c hT hs hs0 hTs
  have : IsManifold I (1 + 1) M := .of_le (n := ∞) (by norm_cast)
  have he := ((f.contMDiffOn_normalExp (P := P) (m := 1) hn (by simp) hdim).contMDiffAt
    ((f.isOpen_normalExpDomain hn hdim).mem_nhds
      (f.zeroSection_mem_normalExpDomain hn x))).mdifferentiableAt one_ne_zero
  -- The line through `v` and its reparametrization by `s`, both through the zero vector.
  have hγ := TotalSpace.hasMFDerivAt_smul_curve (IB := I)
    (⟨x, v⟩ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) (hasDerivAt_id' (0 : ℝ))
  have hσ := TotalSpace.hasMFDerivAt_smul_curve (IB := I)
    (⟨x, v⟩ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) hs
  have h₁ := mfderiv_comp_apply_of_eq (0 : ℝ) hT (f := fun t : ℝ ↦
    (⟨x, t • v⟩ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn))) hγ.mdifferentiableAt
    (by simp [zeroSection]) (1 : ℝ)
  have h₂ := mfderiv_comp_apply_of_eq (0 : ℝ) he (f := fun t : ℝ ↦
    (⟨x, s t • v⟩ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn))) hσ.mdifferentiableAt
    (by simp [hs0, zeroSection]) (1 : ℝ)
  -- The vertical vector `v` is the velocity of the line, which `s` multiplies by `c`.
  have hc : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, P))
      (fun t : ℝ ↦ (⟨x, s t • v⟩ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn))) 0 1 =
      c • mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, P))
        (fun t : ℝ ↦ (⟨x, t • v⟩ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn))) 0 1 := by
    rw [hσ.mfderiv, hγ.mfderiv]
    -- The tangent spaces of the total space are `E × P`; `simp` sees their operations only once
    -- the goal is restated there.
    change ((1 : ℝ) • ((0 : E), c • _) : E × P) = c • ((1 : ℝ) • ((0 : E), (1 : ℝ) • _))
    simp
  have hexp := f.mfderiv_normalExp_zeroSection_apply hn (by simp) hdim x 0 v
  rw [map_zero, zero_add, Bundle.zeroSectionTangentEquiv_symm_inr] at hexp
  have key : mfderiv (I.prod 𝓘(ℝ, P)) J T
      (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
      ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v)) =
      c • f.normalRepresentative x hn v := by
    rw [Bundle.zeroSectionTangentEquiv_symm_inr, ← h₁,
      show T ∘ _ = f.normalExp hn ∘ _ from funext hTs, h₂]
    -- `hc` and `hexp` are stated with the tangent spaces at the points of the curves, which are
    -- only definitionally those at the zero vector; `erw` sees through this.
    erw [hc, map_smul, hexp]
    rfl
  rw [key, map_smul, f.normalClass_normalRepresentative]

omit [ENat.LEInfty m] [IsManifold I (m + 1) M] [I.Boundaryless] in
/-- The radial compression step of the Riemannian tubular neighbourhood theorem: a partial
diffeomorphism extending the normal exponential on a neighbourhood of the zero section, with
target in `O`, is precomposed with a fibrewise radial compression to give a diffeomorphism
of the whole normal bundle onto an open subset of `O`, whose differential along the zero section
multiplies normal classes of vertical vectors by a positive function. -/
private theorem exists_diffeomorph_normalBundle_of_partialDiffeomorph
    [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] [LocallyCompactSpace M]
    (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) {O : Set N} :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ Ψ : PartialDiffeomorph (I.prod 𝓘(ℝ, P)) J
        (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) N ∞,
      (∀ x, zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x ∈ Ψ.source) → Ψ.target ⊆ O →
      ⇑Ψ = f.normalExp hn →
      ∃ W : TopologicalSpace.Opens N, (W : Set N) ⊆ O ∧
        ∃ Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W,
          (∀ x, (Φ (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) : N) = f x) ∧
          ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (v : f.isImmersion.NormalSpace x hn),
            f.isImmersion.normalClass x hn
              (mfderiv (I.prod 𝓘(ℝ, P)) J (fun p ↦ (Φ p : N))
                (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
                ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v))) = c x • v := by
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
  have hW₀src : ∀ p ∈ W₀, p ∈ Ψ.source := fun p hp => hW₀ hp
  let W : TopologicalSpace.Opens N :=
    ⟨Ψ '' W₀, Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source W₀.isOpen hW₀⟩
  have hWt : ∀ y ∈ W, y ∈ Ψ.target := by
    rintro _ ⟨w, hw, rfl⟩
    exact Ψ.map_source (hW₀src w hw)
  have hsymm : ∀ y ∈ W, Ψ.symm y ∈ W₀ := by
    rintro _ ⟨w, hw, rfl⟩
    simpa [Ψ.left_inv (hW₀src w hw)] using hw
  let Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W :=
    { toFun := fun p => ⟨Ψ (Φ₀ p), Φ₀ p, (Φ₀ p).property, rfl⟩
      invFun := fun y => Φ₀.symm ⟨Ψ.symm y, hsymm y y.property⟩
      left_inv := fun p => by
        have := Ψ.left_inv (hW₀src _ (Φ₀ p).property)
        simp [this]
      right_inv := fun y => by
        obtain ⟨y, w, hw, rfl⟩ := y
        refine Subtype.ext ?_
        simp only [Φ₀.apply_symm_apply]
        exact Ψ.right_inv (hWt _ ⟨w, hw, rfl⟩)
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff W _).mp
        (Ψ.contMDiffOn.comp_contMDiff (contMDiff_subtypeVal.comp Φ₀.contMDiff)
          fun p => hW₀src _ (Φ₀ p).property)
      contMDiff_invFun := Φ₀.contMDiff_invFun.comp
        ((TauCeti.ContMDiff.subtypeVal_comp_iff W₀ _).mp
          (Ψ.symm.contMDiffOn.comp_contMDiff contMDiff_subtypeVal
            fun y => hWt y y.property)) }
  -- the value of `Φ` is the `toFun` field above, so this holds by `rfl`
  have hΦ (p : TotalSpace P ν) : ((Φ p : W) : N) = Ψ (Φ₀ p).val := rfl
  refine ⟨W, fun y hy => htarget (hWt y hy), Φ, fun x => ?_, r, hr, fun x v => ?_⟩
  · rw [hΦ, hzero₀]
    exact (congrFun hΨ _).trans (f.normalExp_zeroSection hn x)
  -- Along the line through `v`, `Φ` is the normal exponential of the line reparametrized by
  -- `s(t) = r x (1 + ‖t v‖²)^(-1/2) t`, with `s' 0 = r x`.
  have hd : HasDerivAt (fun t : ℝ ↦ r x * (Real.sqrt (1 + ‖t • v‖ ^ 2))⁻¹ * t) (r x) 0 := by
    have hg : DifferentiableAt ℝ (fun t : ℝ ↦ r x * (Real.sqrt (1 + ‖t • v‖ ^ 2))⁻¹) 0 := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      fun_prop (disch := positivity)
    exact (hg.hasDerivAt.mul (hasDerivAt_id' (0 : ℝ))).congr_deriv (by simp)
  refine f.normalClass_mfderiv_zeroSection_of_apply_smul_eq hdim x v
    ((contMDiff_subtypeVal.comp Φ.contMDiff).mdifferentiableAt (by simp)) hd (by simp)
    fun t ↦ ?_
  rw [hΦ, hΦ₀, congrFun hΨ, smul_smul, smul_smul]

omit [ENat.LEInfty m] [IsManifold I (m + 1) M] in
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
    exact f.exists_diffeomorph_normalBundle_of_partialDiffeomorph hdim Ψ hzero htarget hΨ

end TauCeti.SmoothEmbedding
