/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Analysis.Complex.UnitDisc.Retraction
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.ZeroMultiplicity
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Topology.VectorBundle.Riemannian.FrameCoord
import TauCeti.Topology.VectorBundle.Smul

/-!
# The zero charges of discs for a section of a complex line bundle

Let `E` be a complex line bundle over a space `Y`, and let `α : Y → E` be a continuous map to its
total space, for instance a section, such as the framing section of a Hermitian line on a
four-manifold. A continuous disc `σ : 𝔻 → Y` meets the zero set
`Z = {y | α y = 0 in its fibre}` in `σ⁻¹(Z)`. Since `𝔻` is contractible, `E` has a continuous frame
`φ z : ℂ ≃ E_(π (α (σ z)))` along `σ`, and in such a frame `α ∘ σ` is a continuous function
`c : 𝔻 → ℂ`, `α (σ z) = φ z (c z)`. The **zero charge** `ContinuousMap.sectionZeroCharge α σ` is the
zero charge of the disc `c` in `ℂ` (`ContinuousMap.zeroCharge`): the number of zeros of `α ∘ σ`,
counted with their topological multiplicities.

It does not depend on the frame (`ContinuousMap.sectionZeroCharge_eq_zeroCharge`). Two frames
differ by a continuous nonvanishing function `a : 𝔻 → ℂ`, which changes the coordinate `c` into
`a * c`, and the zero charge is invariant under such gauge changes
(`ContinuousMap.zeroCharge_mul_left`). In particular, when `σ` lands in the base set of a linear
trivialization `e` of `E`, the zero charge is that of the coordinate function
`z ↦ (e (α (σ z))).2` of `α ∘ σ` in `e`
(`ContinuousMap.sectionZeroCharge_eq_zeroCharge_of_mem_baseSet`). So in a local trivialization,
where the framing section is a function `Y → ℂ`, it is the framed charge of the flat chart, the
winding number of `α ∘ σ` along a circle enclosing its zeros
(`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`). For the same reason the zero charge does not
change when `α` is multiplied by a continuous function that vanishes nowhere along `σ`, for instance
a unitary gauge transformation (`ContinuousMap.sectionZeroCharge_eq_of_eq_smul`).

When the fibres carry inner products for which multiplication by `i` is skew-adjoint, the zero
charge is a **framed charge**: if every zero of `α ∘ σ` lies in the open disc of radius `r < 1`, it
is the degree of the loop `ζ ↦ ⟪e, α/|α|⟫ + i ⟪i e, α/|α|⟫` at `σ(r ζ)` of coordinates in the frame
`(e, i e)` of any continuous unit section `e` along `σ`
(`ContinuousMap.sectionZeroCharge_eq_degree_toBasedLoop`). In the complex-linear frame `t ↦ t e`
(`TauCeti.unitFrameEquiv`) the coordinate of `α` is its frame coordinate, so this is the winding
number of that coordinate.

When `σ⁻¹(Z)` is compact, the zero charges obey, for every continuous `α`, the laws of a positive
cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) other than positivity:

* **vacuum**: the zero charge vanishes when `σ` misses `Z`
  (`ContinuousMap.sectionZeroCharge_eq_zero_of_forall_ne_zero`);
* **homotopy**: it is constant along a homotopy whose total preimage of `Z` is compact
  (`ContinuousMap.sectionZeroCharge_eq_of_homotopy`);
* **degree**: it multiplies by the degree of a proper reparametrization `θ : 𝔻 → 𝔻`
  (`ContinuousMap.sectionZeroCharge_comp`);
* **additivity**: it is the sum of the zero charges of finitely many disjoint subdiscs containing
  `σ⁻¹(Z)`, parametrized by orientation-preserving open embeddings `𝔻 → 𝔻`
  (`ContinuousMap.sectionZeroCharge_eq_sum_of_isOpenEmbedding`), in particular of round subdiscs
  (`ContinuousMap.sectionZeroCharge_eq_sum`).

In particular the zero charge only sees `σ` near the zeros of `α ∘ σ`: cutting `σ` off at a radius
`r < 1` by the radial retraction of `𝔻` onto the closed disc of radius `r` does not change it when
every zero of `α ∘ σ` has norm less than `r`
(`ContinuousMap.sectionZeroCharge_comp_discRetraction`).

Each law is the law of `ContinuousMap.zeroCharge` for the coordinate functions, read in a frame
along the whole homotopy, reparametrization or disc. These are the integers that a framing section
of a line bundle on a closed four-manifold assigns to discs, the input of the reconstruction of
pseudoholomorphic curves from positive cohomology assignments.

The zero charge is the relative Euler degree of `α ∘ σ`. Give `E` its canonical orientation as a
real plane bundle (`TauCeti.VectorBundleOrientation.complex`), with Thom class
`U ∈ H²(E, E₀; ℤ)`. When the zero set `A = σ⁻¹(Z)` is compact, the zero charge is the Kronecker
pairing of the relative Euler class `(α ∘ σ)^* U ∈ H²(𝔻, 𝔻 ∖ A; ℤ)` with the fundamental class
`[𝔻]_A` of the disc along `A` (`ContinuousMap.sectionZeroCharge_eq_kronecker_thomClass`). In a
complex frame along `σ`, that relative Euler class is the zero class of the coordinate of `α ∘ σ`
(`TauCeti.VectorBundleOrientation.`
`singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass`), whose pairing is the zero
charge of the coordinate (`ContinuousMap.zeroCharge_eq_kronecker_zeroClass`). For a section `α`,
the class `(α ∘ σ)^* U` is the pull-back along `σ` of the relative Euler class
`α^* U ∈ H²(Y, Y ∖ Z; ℤ)` (`TauCeti.ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq`).

## Main definitions

* `ContinuousMap.sectionZeroCharge α σ`: the zero charge of the disc `σ` for the map `α` to the
  total space of a complex line bundle.

## Main results

* `ContinuousMap.sectionZeroCharge_eq_zeroCharge`: the zero charge in any continuous frame along
  `σ`.
* `ContinuousMap.sectionZeroCharge_eq_zeroCharge_of_mem_baseSet`: the zero charge in a local
  trivialization.
* `ContinuousMap.sectionZeroCharge_eq_of_eq_smul`: invariance under nonvanishing rescaling.
* `ContinuousMap.sectionZeroCharge_eq_of_homotopy`, `ContinuousMap.sectionZeroCharge_comp`,
  `ContinuousMap.sectionZeroCharge_eq_sum_of_isOpenEmbedding`: the homotopy, degree and additivity
  laws; `ContinuousMap.sectionZeroCharge_eq_sum` is additivity over round subdiscs.
* `ContinuousMap.sectionZeroCharge_comp_discRetraction`: cutting a disc off outside its zeros;
  `ContinuousMap.sectionZeroCharge_comp_discRetraction_eq_comp_subdisc` replaces the cut-off disc by
  a subdisc.
* `ContinuousMap.sectionZeroCharge_eq_degree_toBasedLoop`: the zero charge is the degree of a
  boundary loop of the section in a unit frame.
* `ContinuousMap.exists_sectionZeroCharge_comp_eq_zeroCharge`: along a map from a contractible
  space, the zero charges are those of the coordinate function in a frame.
* `ContinuousMap.sectionZeroCharge_eq_kronecker_thomClass`: the zero charge is the relative Euler
  degree, the pairing of the pulled-back Thom class with the fundamental class along the zeros.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Bundle Metric Set Topology TauCeti
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y]
  {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]
  (α : C(Y, TotalSpace ℂ E))

/-- The **zero charge** of a disc `σ : 𝔻 → Y` for a continuous map `α` to the total space of a
complex line bundle `E`, for instance a section: the zero charge (`ContinuousMap.zeroCharge`) of
the coordinate function of `α ∘ σ` in a continuous frame of `E` along `σ`. It counts the zeros of
`α ∘ σ` with their topological multiplicities, does not depend on the frame
(`ContinuousMap.sectionZeroCharge_eq_zeroCharge`), and is `0` when the zero set of `α ∘ σ` is not
compact. -/
def sectionZeroCharge (σ : C(𝔻, Y)) : ℤ :=
  (ContinuousMap.id ℂ).zeroCharge
    (exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)).choose_spec.choose

/-- **The zero charge in a frame.** If `φ` is a continuous frame of `E` along a map `g` and `c` is
the coordinate function of `α ∘ σ` in it, then the zero charge of `σ` for `α` is the zero charge of
the disc `c` in `ℂ`. -/
theorem sectionZeroCharge_eq_zeroCharge {σ : C(𝔻, Y)} {g : 𝔻 → Y} {φ : ∀ z, ℂ ≃L[ℂ] E (g z)}
    (hφ : Continuous fun q : 𝔻 × ℂ ↦ TotalSpace.mk' ℂ (g q.1) (φ q.1 q.2)) {c : C(𝔻, ℂ)}
    (hc : ∀ z, TotalSpace.mk' ℂ (g z) (φ z (c z)) = α (σ z)) :
    α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge c := by
  have hspec := (exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)).choose_spec
  set ψ := (exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)).choose
  set c' := hspec.choose
  obtain ⟨hψ, hc'⟩ := hspec.choose_spec
  -- The two frames differ by a continuous family `A` of automorphisms of `ℂ`.
  obtain ⟨A, hA, hAφ⟩ := exists_continuous_transition_of_continuous_frame (𝕜 := ℂ)
    (g := fun z ↦ ((α.comp σ) z).proj) (fun z ↦ congrArg TotalSpace.proj (hc z)) hφ hψ
  -- `A` is multiplication by the nonvanishing function `a`, which turns `c` into `c'`.
  let a : C(𝔻, ℂ) := ⟨fun z ↦ A z 1, hA.clm_apply continuous_const⟩
  have ha (z : 𝔻) : a z ≠ 0 := (A z).map_ne_zero_iff.2 one_ne_zero
  have hac : c' = a * c := by
    ext z
    have h := (hc' z).trans ((hc z).symm.trans (hAφ z (c z)).symm)
    have ha1 : a z = A z 1 := rfl
    have h2 : A z (c z) = c z * A z 1 := by
      simpa using (A z).map_smul (c z) 1
    rw [(ψ z).injective (TotalSpace.mk_inj.1 h), mul_apply, h2, ha1, mul_comm]
  -- By definition, the zero charge is computed in the chosen frame `ψ`.
  have hdef : α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge c' := rfl
  rw [hdef, hac]
  exact id_zeroCharge_mul_left c ha

omit [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ y, IsTopologicalAddGroup (E y)]
  [∀ y, ContinuousSMul ℂ (E y)] in
/-- The value of `α ∘ G` is the frame applied to its coordinate. -/
private theorem snd_eq_frame_apply {B : Type*} {G : B → Y} {Φ : ∀ b, ℂ ≃L[ℂ] E (α (G b)).proj}
    {C : B → ℂ} (hC : ∀ b, TotalSpace.mk' ℂ (α (G b)).proj (Φ b (C b)) = α (G b)) (b : B) :
    (α (G b)).snd = Φ b (C b) :=
  (TotalSpace.mk_inj.1 ((hC b).trans (TotalSpace.eta _).symm)).symm

/-- A frame along `α ∘ G` and the coordinate in it, read along a map `j : 𝔻 → B` with
`G ∘ j = σ`, compute the zero charge of `σ`. -/
private theorem sectionZeroCharge_eq_comp {B : Type*} [TopologicalSpace B] {G : C(B, Y)}
    {Φ : ∀ b, ℂ ≃L[ℂ] E (α (G b)).proj}
    (hΦ : Continuous fun q : B × ℂ ↦ TotalSpace.mk' ℂ (α (G q.1)).proj (Φ q.1 q.2))
    {C : C(B, ℂ)} (hC : ∀ b, TotalSpace.mk' ℂ (α (G b)).proj (Φ b (C b)) = α (G b))
    {σ : C(𝔻, Y)} (j : C(𝔻, B)) (hσ : ∀ z, G (j z) = σ z) :
    α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge (C.comp j) :=
  α.sectionZeroCharge_eq_zeroCharge (g := fun z ↦ (α (G (j z))).proj) (φ := fun z ↦ Φ (j z))
    (hΦ.comp (j.continuous.prodMap continuous_id)) fun z ↦ (hC (j z)).trans (by rw [hσ])

omit [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ y, IsTopologicalAddGroup (E y)]
  [∀ y, ContinuousSMul ℂ (E y)] in
/-- The coordinate of `α ∘ G` vanishes exactly at the zeros of `α ∘ G`. -/
private theorem preimage_coordinate_zero {B : Type*} {G : B → Y}
    {Φ : ∀ b, ℂ ≃L[ℂ] E (α (G b)).proj} {C : B → ℂ}
    (hC : ∀ b, TotalSpace.mk' ℂ (α (G b)).proj (Φ b (C b)) = α (G b)) :
    C ⁻¹' ((ContinuousMap.id ℂ) ⁻¹' {0}) = G ⁻¹' {y | (α y).snd = 0} := by
  ext b
  simp [snd_eq_frame_apply α hC b]

/-- The zero charge vanishes when the zero set of `α ∘ σ` is not compact. -/
@[simp]
theorem sectionZeroCharge_of_not_isCompact {σ : C(𝔻, Y)}
    (h : ¬IsCompact {z | (α (σ z)).snd = 0}) : α.sectionZeroCharge σ = 0 := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id]
  exact zeroCharge_of_not_isCompact ((preimage_coordinate_zero α hC).symm ▸ h)

/-- **Vacuum.** The zero charge of a disc missing the zeros of `α` vanishes. -/
theorem sectionZeroCharge_eq_zero_of_forall_ne_zero {σ : C(𝔻, Y)}
    (h : ∀ z, (α (σ z)).snd ≠ 0) : α.sectionZeroCharge σ = 0 := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id]
  refine zeroCharge_eq_zero_of_forall_ne_zero fun z hz ↦ h z ?_
  rw [snd_eq_frame_apply α hC z, (Φ z).map_eq_zero_iff]
  exact hz

/-- **Cutting a disc off outside its zeros.** If every zero of `α ∘ σ` has norm less than
`r < 1`, the zero charge of `σ` for `α` is that of `σ ∘ D_r`, where `D_r` is the radial retraction
of `𝔻` onto the closed disc of radius `r` (`TauCeti.Complex.UnitDisc.discRetraction`). -/
theorem sectionZeroCharge_comp_discRetraction {σ : C(𝔻, Y)} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hσ : ∀ z, (α (σ z)).snd = 0 → ‖(z : ℂ)‖ < r) :
    α.sectionZeroCharge (σ.comp (discRetraction r hr hr₁)) = α.sectionZeroCharge σ := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  rw [α.sectionZeroCharge_eq_comp hΦ hC (discRetraction r hr hr₁) fun _ ↦ rfl,
    α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id]
  -- The zeros of the coordinate of `σ` are those of `α ∘ σ`.
  exact zeroCharge_comp_discRetraction hr hr₁ fun z hz ↦
    hσ z (by rw [snd_eq_frame_apply α hC z, show C z = 0 from hz, map_zero])

/-- **The zero charge in a local trivialization.** If `σ` lands in the base set of a linear
trivialization `e` of `E` and `c` is the coordinate function `z ↦ (e (α (σ z))).2` of `α ∘ σ` in
`e`, the zero charge of `σ` for `α` is the zero charge of the disc `c` in `ℂ`. -/
theorem sectionZeroCharge_eq_zeroCharge_of_mem_baseSet (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℂ]
    {σ : C(𝔻, Y)} (he : ∀ z, (α (σ z)).proj ∈ e.baseSet) {c : C(𝔻, ℂ)}
    (hc : ∀ z, (e (α (σ z))).2 = c z) :
    α.sectionZeroCharge σ = (ContinuousMap.id ℂ).zeroCharge c := by
  let g : 𝔻 → Y := fun z ↦ (α (σ z)).proj
  have hg : Continuous g := (FiberBundle.continuous_proj ℂ E).comp (α.comp σ).continuous
  refine α.sectionZeroCharge_eq_zeroCharge (g := g)
    (φ := fun z ↦ (e.continuousLinearEquivAt ℂ _ (he z)).symm) ?_ fun z ↦ ?_
  · refine (e.continuousOn_symm.comp_continuous (hg.prodMap continuous_id)
      fun q ↦ ⟨he q.1, mem_univ _⟩).congr fun q ↦ ?_
    simp [e.symm_continuousLinearEquivAt_eq (R := ℂ) (he q.1), e.symmL_apply (R := ℂ) (he q.1), g]
  · rw [← hc z]
    simp [e.symm_continuousLinearEquivAt_eq (R := ℂ) (he z), e.symmL_apply (R := ℂ) (he z),
      e.symm_proj_apply _ (he z), g]

/-- **Gauge invariance.** If, along `σ`, `β` is `α` multiplied by a continuous function `u` on the
disc that vanishes nowhere, then `β` and `α` give `σ` the same zero charge. -/
theorem sectionZeroCharge_eq_of_eq_smul {β : C(Y, TotalSpace ℂ E)} {σ : C(𝔻, Y)} {u : C(𝔻, ℂ)}
    (hβ : ∀ z, β (σ z) = TotalSpace.mk' ℂ (α (σ z)).proj (u z • (α (σ z)).snd))
    (hu : ∀ z, u z ≠ 0) :
    β.sectionZeroCharge σ = α.sectionZeroCharge σ := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  -- In the frame `Φ`, the coordinate of `β ∘ σ` is `u * C`.
  have hβC (z : 𝔻) :
      TotalSpace.mk' ℂ (α (σ z)).proj (Φ z ((u * C) z)) = β (σ z) := by
    rw [hβ, snd_eq_frame_apply α hC z]
    simp [← smul_eq_mul, map_smul]
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id,
    β.sectionZeroCharge_eq_zeroCharge hΦ hβC]
  exact id_zeroCharge_mul_left C hu

/-- **Homotopy invariance.** The zero charge is constant along a homotopy of discs whose total
preimage of the zeros of `α` in `[0, 1] × 𝔻` is compact. -/
theorem sectionZeroCharge_eq_of_homotopy {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁)
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' {y | (α y).snd = 0})) :
    α.sectionZeroCharge σ₀ = α.sectionZeroCharge σ₁ := by
  -- A frame along the whole homotopy, over the contractible paracompact `[0, 1] × 𝔻`.
  obtain ⟨Φ, C, hΦ, hC⟩ :=
    exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp F.toContinuousMap)
  -- The coordinate `C` is a homotopy between the coordinates of the two ends.
  let j (t : unitInterval) : C(𝔻, unitInterval × 𝔻) := ⟨fun z ↦ (t, z), by fun_prop⟩
  rw [α.sectionZeroCharge_eq_comp hΦ hC (j 0) F.apply_zero,
    α.sectionZeroCharge_eq_comp hΦ hC (j 1) F.apply_one]
  let H : (C.comp (j 0)).Homotopy (C.comp (j 1)) :=
    { toContinuousMap := C
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  exact zeroCharge_eq_of_homotopy _ H ((preimage_coordinate_zero α hC).symm ▸ hF)

/-- **The degree law.** For a proper reparametrization `θ : 𝔻 → 𝔻` of a disc `σ` with compact
preimage of the zeros of `α`, the zero charge of `σ ∘ θ` is `deg θ` times that of `σ`, the degree
being taken for any orientation `o` of `𝔻` on both sides. -/
theorem sectionZeroCharge_comp (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) {θ : C(𝔻, 𝔻)} (hθ : IsProperMap θ) :
    α.sectionZeroCharge (σ.comp θ) =
      o.degree o Complex.finrank_real_complex θ * α.sectionZeroCharge σ := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  rw [α.sectionZeroCharge_eq_comp hΦ hC θ fun _ ↦ rfl,
    α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id]
  exact zeroCharge_comp o ((preimage_coordinate_zero α hC).symm ▸ h) hθ

/-- **Additivity over embedded subdiscs.** If finitely many orientation-preserving open embeddings
`eᵢ : 𝔻 → 𝔻` with pairwise disjoint images contain every zero of `α ∘ σ`, and the zeros of `α ∘ σ`
form a compact set, the zero charge of `σ` is the sum of the zero charges of the restrictions
`σ ∘ eᵢ`. Orientation-preserving means that `eᵢ` read in `ℂ` pulls the canonical orientation of
`ℂ` back to its restriction to `𝔻`. -/
theorem sectionZeroCharge_eq_sum_of_isOpenEmbedding {ι : Type} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) (e : ι → C(𝔻, 𝔻))
    (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap
      (Complex.UnitDisc.isOpenEmbedding_coe.comp (he i)) =
        (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, (α (σ z)).snd = 0 → ∃ i, z ∈ range (e i)) :
    α.sectionZeroCharge σ = ∑ i, α.sectionZeroCharge (σ.comp (e i)) := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  have hZ := preimage_coordinate_zero α hC
  rw [α.sectionZeroCharge_eq_comp hΦ hC (ContinuousMap.id 𝔻) fun _ ↦ rfl, C.comp_id,
    zeroCharge_eq_sum_of_isOpenEmbedding (hZ.symm ▸ h) e he ho hdisj fun z hz ↦ hcov z ?_]
  · exact Finset.sum_congr rfl fun i _ ↦
      (α.sectionZeroCharge_eq_comp hΦ hC (e i) fun _ ↦ rfl).symm
  · exact (Set.ext_iff.1 hZ z).1 hz

/-- **Additivity.** If finitely many disjoint round subdiscs `B(cᵢ, rᵢ) ⊆ 𝔻` contain every zero
of `α ∘ σ`, and the zeros of `α ∘ σ` form a compact set, the zero charge of `σ` is the sum of the
zero charges of the restrictions of `σ` to these subdiscs. -/
theorem sectionZeroCharge_eq_sum {ι : Type} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) (c : ι → ℂ) (r : ι → ℝ)
    (hc : ∀ i, ‖c i‖ + r i ≤ 1) (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hcov : ∀ z, (α (σ z)).snd = 0 → ∃ i, (z : ℂ) ∈ ball (c i) (r i)) :
    α.sectionZeroCharge σ =
      ∑ i, α.sectionZeroCharge (σ.comp (subdisc (c i) (r i) (hc i) (hr i))) :=
  α.sectionZeroCharge_eq_sum_of_isOpenEmbedding h _ (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ ↦ comap_coe_comp_subdisc_complexHomologicalOrientation)
    (fun _ _ hij ↦ disjoint_range_subdisc (hdisj hij)) fun z hz ↦
      (hcov z hz).imp fun _ ↦ mem_range_subdisc.2

/-- **Cutting off is restriction to a subdisc.** If every zero of `α ∘ σ ∘ D_ρ` has norm less than
`ρ₀ < ρ`, where `D_ρ` is the radial retraction of `𝔻` onto the closed disc of radius `ρ`, the zero
charge of `σ ∘ D_ρ` for `α` is that of the restriction of `σ` to the subdisc `B(0, ρ)`. -/
theorem sectionZeroCharge_comp_discRetraction_eq_comp_subdisc {σ : C(𝔻, Y)} {ρ₀ ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρ₀ : ρ₀ < ρ)
    (hσ : ∀ z, (α (σ (discRetraction ρ hρ.le hρ₁ z))).snd = 0 → ‖(z : ℂ)‖ < ρ₀) :
    α.sectionZeroCharge (σ.comp (discRetraction ρ hρ.le hρ₁)) =
      α.sectionZeroCharge (σ.comp (subdisc 0 ρ (by simpa using hρ₁.le) hρ)) := by
  have hα : IsCompact ((σ.comp (discRetraction ρ hρ.le hρ₁)) ⁻¹' {y | (α y).snd = 0}) :=
    (Complex.UnitDisc.isCompact_setOf_norm_le (hρ₀.trans hρ₁)).of_isClosed_subset
      ((α.continuous.isClosed_setOf_snd_eq_zero (𝕜 := ℂ)).preimage (ContinuousMap.continuous _))
      fun z hz ↦ (hσ z hz).le
  rw [α.sectionZeroCharge_eq_sum (ι := Unit) hα (fun _ ↦ 0) (fun _ ↦ ρ)
    (fun _ ↦ by simpa using hρ₁.le) (fun _ ↦ hρ) (fun i j hij ↦ (hij rfl).elim)
    fun z hz ↦ ⟨(), mem_ball_zero_iff.2 ((hσ z hz).trans hρ₀)⟩,
    Finset.univ_unique, Finset.sum_singleton, ContinuousMap.comp_assoc]
  congr 2
  ext1 z
  refine discRetraction_apply_of_norm_le ?_
  simpa [abs_of_pos hρ] using mul_le_of_le_one_right hρ.le z.norm_lt_one.le

/-- **The zero charges along a map are those of a function.** Along a continuous map `G : B → Y`
from a contractible paracompact R₁ space, for instance the disc `𝔻` or the cylinder
`[0, 1] × 𝔻`, the zero charges of the discs `G ∘ τ` for `α` are the zero charges of the discs `τ`
for one continuous function `c : B → ℂ`, which vanishes exactly where `α ∘ G` does: the coordinate
of `α ∘ G` in a continuous frame of `E` along it. -/
theorem exists_sectionZeroCharge_comp_eq_zeroCharge {B : Type*} [TopologicalSpace B] [R1Space B]
    [ParacompactSpace B] [ContractibleSpace B] (G : C(B, Y)) :
    ∃ c : C(B, ℂ), (∀ τ : C(𝔻, B), α.sectionZeroCharge (G.comp τ) = c.zeroCharge τ) ∧
      ∀ b, c b = 0 ↔ (α (G b)).snd = 0 := by
  obtain ⟨Φ, C, hΦ, hC⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp G)
  refine ⟨C, fun τ ↦ ?_, fun b ↦ ?_⟩
  · rw [α.sectionZeroCharge_eq_comp hΦ hC τ fun _ ↦ rfl, id_zeroCharge_comp]
  · rw [snd_eq_frame_apply α hC b, (Φ b).map_eq_zero_iff]

end ContinuousMap

/-! ### Zero charges as framed charges -/

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y] {V : Y → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [IsContinuousRiemannianBundle ℂ V]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ ℂ V] {J : Π x : Y, V x →L[ℝ] V x}

/-- **Framed charges are zero charges.** Let `V` be a complex line bundle with fibre inner products
for which multiplication by `i`, written `J`, is skew-adjoint, `α` a continuous section and `σ` a
disc. If every zero of `α ∘ σ` lies in the open disc of radius `r < 1`, then the zero charge of
`σ` for `α` is the degree of the loop `ζ ↦ ⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` at `σ(r ζ)`, for every
continuous unit section `e` of `V` along `σ`. -/
theorem sectionZeroCharge_eq_degree_toBasedLoop (hJ : ∀ x (v : V x), J x v = Complex.I • v)
    (hJs : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b)) {α : Π x : Y, V x}
    (hα : Continuous fun x ↦ TotalSpace.mk' ℂ (E := V) x (α x)) {σ : C(𝔻, Y)}
    {e : Π z : 𝔻, V (σ z)} (he : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (σ z) (e z))
    (he₁ : ∀ z, ‖e z‖ = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hzero : ∀ z : 𝔻, α (σ z) = 0 → ‖(z : ℂ)‖ < r) {d : C(Circle, Circle)}
    (hd : ∀ (ζ : Circle) (hζ : ‖(r : ℂ) * ζ‖ < 1), (d ζ : ℂ) =
      frameCoord (J (σ (Complex.UnitDisc.mk _ hζ))) (e (Complex.UnitDisc.mk _ hζ))
        (‖α (σ (Complex.UnitDisc.mk _ hζ))‖⁻¹ • α (σ (Complex.UnitDisc.mk _ hζ)))) :
    sectionZeroCharge ⟨_, hα⟩ σ = Circle.degree d.toBasedLoop := by
  have hJJ (x : Y) (v : V x) : J x (J x v) = -v := by simp [hJ, smul_smul]
  have hV (x : Y) : Module.finrank ℝ (V x) = 2 :=
    (VectorBundle.finrank_eq ℝ ℂ V x).trans Complex.finrank_real_complex
  -- In the complex-linear frame `t ↦ t e`, the coordinate of `α` is its frame coordinate `c`.
  let c : C(𝔻, ℂ) := ⟨fun z ↦ frameCoord (J (σ z)) (e z) (α (σ z)),
    he.frameCoord_bundle_of_eq_smul (fun z ↦ hJ (σ z)) (hα.comp σ.continuous)⟩
  have hφ : Continuous fun q : 𝔻 × ℂ ↦
      TotalSpace.mk' ℂ (E := V) (σ q.1) (unitFrameEquiv (hJ _) (hJs _) (hV _) (he₁ q.1) q.2) := by
    simp only [unitFrameEquiv_apply]
    exact Continuous.smul_totalSpace (𝕜 := ℂ) continuous_snd (he.comp continuous_fst)
  have hc (z : 𝔻) :
      TotalSpace.mk' ℂ (E := V) (σ z) (unitFrameEquiv (hJ _) (hJs _) (hV _) (he₁ z) (c z)) =
        (⟨_, hα⟩ : C(Y, TotalSpace ℂ V)) (σ z) := by
    have := (unitFrameEquiv (hJ _) (hJs _) (hV _) (he₁ z)).apply_symm_apply (α (σ z))
    rw [unitFrameEquiv_symm_apply] at this
    exact congrArg (TotalSpace.mk' ℂ (σ z)) this
  rw [sectionZeroCharge_eq_zeroCharge _ hφ hc]
  refine zeroCharge_eq_degree_toBasedLoop (z₀ := 0) hr (closedBall_subset_ball hr₁)
    (fun z hz ↦ mem_ball_zero_iff.2 (hzero z ?_)) fun ζ hζ ↦ ?_
  · by_contra hα₀
    exact frameCoord_ne_zero (hJs _) (hJJ _) (hV _) (fun h ↦ by simpa [h] using he₁ z) hα₀ hz
  · have hζ' : ‖(r : ℂ) * ζ‖ < 1 := by simpa using hζ
    have hmk : Complex.UnitDisc.mk _ hζ = Complex.UnitDisc.mk _ hζ' := by
      congr 1
      exact zero_add _
    rw [hmk, hd ζ hζ', frameCoord_inv_norm_smul_of_norm_eq_one (hJs _) (hJJ _) (hV _) (he₁ _)]
    simp only [ContinuousMap.id_apply, ContinuousMap.coe_mk, c]

/-- **Framed charges of a disc in `ℂ`.** If every zero of `α ∘ G` on `𝔻` lies in the open disc of
radius `r < 1`, and every boundary loop at radius `r` of the coordinates of `α / |α|` in the unit
frame `(e, J e)` has degree `n`, then the zero charge of the restriction of `G` to `𝔻` is `n`. -/
theorem sectionZeroCharge_comp_coe_eq (hJ : ∀ x (v : V x), J x v = Complex.I • v)
    (hJs : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b)) {α : Π x : Y, V x}
    (hα : Continuous fun x ↦ TotalSpace.mk' ℂ (E := V) x (α x)) (G : C(ℂ, Y))
    {e : Π z, V (G z)} (he : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (G z) (e z))
    (he₁ : ∀ z, ‖e z‖ = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hzero : ∀ z : 𝔻, α (G z) = 0 → ‖(z : ℂ)‖ < r) {n : ℤ}
    (hn : ∀ d : C(Circle, Circle), (∀ ζ : Circle, (d ζ : ℂ) =
      frameCoord (J (G (r * ζ))) (e (r * ζ)) (‖α (G (r * ζ))‖⁻¹ • α (G (r * ζ)))) →
      Circle.degree d.toBasedLoop = n) :
    sectionZeroCharge ⟨_, hα⟩ (G.comp ⟨(↑), Complex.UnitDisc.continuous_coe⟩) = n := by
  have hJJ (x : Y) (v : V x) : J x (J x v) = -v := by simp [hJ, smul_smul]
  have hV (x : Y) : Module.finrank ℝ (V x) = 2 :=
    (VectorBundle.finrank_eq ℝ ℂ V x).trans Complex.finrank_real_complex
  have hcirc : Continuous fun ζ : Circle ↦ (r : ℂ) * ζ := continuous_const.mul continuous_subtypeVal
  -- The section has no zero on the circle of radius `r`.
  have hne (ζ : Circle) : α (G (r * ζ)) ≠ 0 := fun h ↦ by
    have hζ : ‖(r : ℂ) * ζ‖ < 1 := by simpa [abs_of_pos hr] using hr₁
    have := hzero (Complex.UnitDisc.mk _ hζ) (by rwa [Complex.UnitDisc.coe_mk])
    simp [abs_of_pos hr] at this
  -- The boundary loop of `α` at radius `r` in the frame `e`.
  let f : C(Circle, ℂ) := ⟨fun ζ ↦ frameCoord (J (G (r * ζ))) (e (r * ζ)) (α (G (r * ζ))),
    (he.comp hcirc).frameCoord_bundle_of_eq_smul (fun ζ ↦ hJ (G (r * ζ)))
      (hα.comp (G.continuous.comp hcirc))⟩
  have hf (ζ : Circle) : f ζ ≠ 0 :=
    frameCoord_ne_zero (hJs _) (hJJ _) (hV _) (fun h ↦ by simpa [h] using he₁ (r * ζ)) (hne ζ)
  have hd (ζ : Circle) : ((f.normalizeToCircle hf ζ : Circle) : ℂ) =
      frameCoord (J (G (r * ζ))) (e (r * ζ)) (‖α (G (r * ζ))‖⁻¹ • α (G (r * ζ))) := by
    rw [coe_normalizeToCircle_apply,
      frameCoord_inv_norm_smul_of_norm_eq_one (hJs _) (hJJ _) (hV _) (he₁ _)]
    simp only [ContinuousMap.coe_mk, f]
  rw [← hn _ hd]
  -- `(G.comp (↑)) z` is `G z` and `↑(UnitDisc.mk w _)` is `w` by definition, so `hzero` and `hd`
  -- apply as they stand; `hd` cannot be rewritten into this form, because the fibre `V (G w)` of
  -- the frame `e` depends on the point.
  exact sectionZeroCharge_eq_degree_toBasedLoop hJ hJs hα
    (σ := G.comp ⟨(↑), Complex.UnitDisc.continuous_coe⟩) (e := fun z : 𝔻 ↦ e z)
    (he.comp Complex.UnitDisc.continuous_coe) (fun z ↦ he₁ z) hr hr₁ hzero fun ζ _ ↦ hd ζ

end ContinuousMap

/-! ### The zero charge as a relative Euler degree -/

namespace ContinuousMap

variable {Y : Type} [TopologicalSpace Y]
  {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, IsScalarTower ℝ ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

/-- **The zero charge is the relative Euler degree.** Let `E` be a complex line bundle with its
canonical orientation as a real plane bundle (`TauCeti.VectorBundleOrientation.complex`) and Thom
class `U ∈ H²(E, E₀; ℤ)`, and let `α : Y → E` be continuous. For a disc `σ : 𝔻 → Y` whose zero
set `A = {z | α (σ z) = 0}` is compact, the zero charge of `σ` for `α` is the Kronecker pairing of
the relative Euler class `(α ∘ σ)^* U ∈ H²(𝔻, 𝔻 ∖ A; ℤ)`, the pull-back of the Thom class along
`α ∘ σ : (𝔻, 𝔻 ∖ A) ⟶ (E, E₀)`, with the fundamental class `[𝔻]_A` of the disc along `A`. -/
theorem sectionZeroCharge_eq_kronecker_thomClass (α : C(Y, TotalSpace ℂ E)) {σ : C(𝔻, Y)}
    (h : IsCompact {z | (α (σ z)).snd = 0}) :
    α.sectionZeroCharge σ =
      (((TopPair.ofSubset ({z | (α (σ z)).snd = 0}ᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero (α.comp σ) fun _ hz ↦ hz) 2
          ((VectorBundleOrientation.reindex (finCongr (by simp))
            (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex))).hom
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex h)).down := by
  -- Read `α ∘ σ` in a continuous complex frame `φ` along it, with coordinate `c`.
  obtain ⟨φ, c, hφ, hc⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (α.comp σ)
  have hcα (z : 𝔻) : φ z (c z) = (α (σ z)).snd :=
    (TotalSpace.mk_inj.1 ((hc z).trans (TotalSpace.eta _).symm))
  have hcS (z : 𝔻) (hz : z ∉ {z | (α (σ z)).snd = 0}) : c z ≠ 0 :=
    fun h0 ↦ hz (by rw [Set.mem_ofPred_eq, ← hcα z, h0, map_zero])
  -- The relative Euler class is the zero class of `c`.
  have ho (z : 𝔻) : Orientation.map (Fin 2) ((φ z).restrictScalars' ℝ).toLinearEquiv
      Complex.orientation = VectorBundleOrientation.reindex (finCongr (by simp))
        (VectorBundleOrientation.complex ℂ E) ((α.comp σ) z).proj := by
    rw [ContinuousLinearEquiv.restrictScalars'_toLinearEquiv]
    exact VectorBundleOrientation.map_orientation_eq_reindex_complex _ (φ z).toLinearEquiv
  have hφ' : Continuous fun q : 𝔻 × ℂ ↦
      TotalSpace.mk' ℂ ((α.comp σ) q.1).proj ((φ q.1).restrictScalars' ℝ q.2) := by
    simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using hφ
  have hcα' (z : 𝔻) : (φ z).restrictScalars' ℝ (c z) = ((α.comp σ) z).snd := by
    rw [ContinuousLinearEquiv.coe_restrictScalars']
    exact hcα z
  have hK :=
    VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass _
      (α.comp σ) (S := {z | (α (σ z)).snd = 0}) (fun _ hz ↦ hz)
      (fun z ↦ (φ z).restrictScalars' ℝ) hφ' ho c hcα' hcS
  rw [hK, α.sectionZeroCharge_eq_zeroCharge hφ hc]
  -- The zero set of `α ∘ σ` is that of `c`, and the zero charge of `c` is the pairing of its zero
  -- class with the fundamental class along it.
  have hS : {z | (α (σ z)).snd = 0} = c ⁻¹' ((ContinuousMap.id ℂ) ⁻¹' {0}) := by
    ext z
    rw [Set.mem_ofPred_eq, ← hcα z, Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff,
      ContinuousMap.id_apply, (φ z).map_eq_zero_iff]
  -- Replace the zero set of `α ∘ σ` by that of `c` in the goal and in the hypotheses it depends on.
  clear hK
  generalize {z | (α (σ z)).snd = 0} = S at h hcS hS ⊢
  subst hS
  -- `(ContinuousMap.id ℂ).comp c` is `c` by definition (`ContinuousMap.id_comp`), so this is the
  -- pairing for the zero charge of `c`.
  exact (ContinuousMap.id ℂ).zeroCharge_eq_kronecker_zeroClass h

end ContinuousMap
