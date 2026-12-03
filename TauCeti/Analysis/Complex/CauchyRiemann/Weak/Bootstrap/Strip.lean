/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.Boundary
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance

/-!
# Elliptic bootstrapping on a strip with totally real boundary conditions on both edges

Let `Ω ⊆ ℂ` be open, write `z = s + i t` and `S = Ω ∩ {0 ≤ t ≤ 1}`, the part of `Ω` in the
closed strip `ℝ × [0, 1]`, and let `V` be a finite-dimensional real inner product space with two
isometric involutions `R₀` and `R₁`, whose fixed spaces play the role of the totally real boundary
conditions on the two edges `t = 0` and `t = 1`. Let `u` be a weak solution on `S` of the nonlinear
Cauchy–Riemann equation

`∂ₛu + J(z, u) ∂ₜu = η(z, u)`

in the sense of `TauCeti.IsWeakCauchyRiemannOn p S J η u`, for `p > 2`, with `J(z, u z)² = -1`,
the boundary conditions `u(s) ∈ Fix R₀` and `u(s + i) ∈ Fix R₁` for real `s`, and `J` anticommuting
with `R₀` along the lower edge and with `R₁` along the upper edge. If `J` and `η` are of class `C^ℓ`
up to the edges near the graph of `u`, then `u` is of class `C^ℓ` on `S`, including at the points
of both edges (`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_strip`). This is the form of elliptic
regularity used for holomorphic strips with boundary on two Lagrangians, as in Floer's strips.

The lower edge is the half-plane theorem `TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_halfPlane`
applied on `Ω ∩ {t < 1}`. The upper edge is reduced to the lower one by the rotation
`ρ(z) = i - z` by the angle `π`, which exchanges the two edges and preserves the orientation of the
strip: `u ∘ ρ` is a weak solution of the equation with the field `J ∘ ρ` and the term `-η ∘ ρ`
(`TauCeti.IsWeakCauchyRiemannOn.comp_real_mul_add`), whose lower edge is the upper edge of `u`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 (Theorem B.4.1 and Remark B.4.3).
-/

public section

open MeasureTheory TopologicalSpace Complex Set
open scoped ENNReal ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {W : Set (ℂ × V)} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
  {R₀ R₁ : V ≃ₗᵢ[ℝ] V} {p : ℝ≥0∞}

/-- The lower edge: the half-plane theorem `TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_halfPlane`
on `Ω ∩ {t < 1}` gives the regularity on `Ω ∩ {0 ≤ t < 1}`. -/
private theorem contDiffOn_of_isWeakCauchyRiemannOn_strip_Ico (hp : 2 < p) {ℓ : ℕ∞}
    (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (huW : ∀ z ∈ (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1, (z, u z) ∈ W)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1), J z (u z) * J z (u z) = -1)
    (hR₀ : Function.Involutive R₀) (huR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → R₀ (u s) = u s)
    (hJR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R₀ (J s (u s) v) = -J s (u s) (R₀ v))
    (h : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1) J η u) :
    ContDiffOn ℝ ℓ u ((Ω : Set ℂ) ∩ im ⁻¹' Ico 0 1) := by
  have hlt : IsOpen {z : ℂ | z.im < 1} := isOpen_lt continuous_im continuous_const
  set Ω₀ : Opens ℂ := Ω ⊓ ⟨_, hlt⟩
  have hΩ₀ : (Ω₀ : Set ℂ) ∩ {z | 0 ≤ z.im} = (Ω : Set ℂ) ∩ im ⁻¹' Ico 0 1 := by
    ext z
    simp [Ω₀, and_assoc, and_comm (a := z.im < 1)]
  have hS₀ : (Ω₀ : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1 :=
    fun z hz => ⟨hz.1.1, hz.2, hz.1.2.le⟩
  rw [← hΩ₀]
  exact contDiffOn_of_isWeakCauchyRiemannOn_halfPlane hp
    (hW.inter (isOpen_lt (continuous_im.comp continuous_fst) continuous_const))
    (hJ.mono fun x hx => ⟨hx.1.1, hx.2, hx.1.2.le⟩) (hη.mono fun x hx => ⟨hx.1.1, hx.2, hx.1.2.le⟩)
    (fun z hz => ⟨huW z (hS₀ hz), hz.1.2⟩) (ae_restrict_of_ae_restrict_of_subset hS₀ hJ2) hR₀
    (fun s hs => huR₀ s hs.1) (fun s hs => hJR₀ s hs.1) (h.mono hS₀)

/-- Almost-everywhere statements on a measurable set `S` pull back along the rotation
`z ↦ i - z`, which preserves Lebesgue measure. -/
private theorem ae_restrict_preimage_I_sub {S : Set ℂ} (hS : MeasurableSet S) {P : ℂ → Prop}
    (h : ∀ᵐ z ∂volume.restrict S, P z) :
    ∀ᵐ z ∂volume.restrict ((fun z => I - z) ⁻¹' S), P (I - z) := by
  have hρ : (fun z : ℂ => I - z) = (· + I) ∘ LinearIsometryEquiv.neg ℝ (E := ℂ) := by
    ext1 z
    simp [neg_add_eq_sub]
  have hρm : MeasurePreserving (fun z : ℂ => I - z) volume volume := hρ ▸
    (measurePreserving_add_right volume I).comp
      (LinearIsometryEquiv.neg ℝ (E := ℂ)).measurePreserving
  exact (hρm.restrict_preimage hS).quasiMeasurePreserving.ae h

/-- **Regularity of weak solutions on a strip with totally real boundary conditions.** Let
`2 < p ≤ ∞` and `ℓ ≤ ∞`, and let `R₀` and `R₁` be isometric involutions of `V`. Let `J` and `η` be
of class `C^ℓ` jointly in `(z, x)` on `W ∩ {0 ≤ z.im ≤ 1}`, for an open set `W` containing the
graph of `u` over `S = Ω ∩ {0 ≤ z.im ≤ 1}`, with `J(z, u z)² = -1` for almost every `z ∈ S`.
Suppose that, for real `s`, `u(s)` is fixed by `R₀` and `J(s, u s)` anticommutes with `R₀` when
`s ∈ Ω`, and `u(s + i)` is fixed by `R₁` and `J(s + i, u(s + i))` anticommutes with `R₁` when
`s + i ∈ Ω`. A weak solution `u` on `S` of `∂ₛu + J(z, u) ∂ₜu = η(z, u)` is then of class `C^ℓ`
on `S`, including at the points of both edges. -/
theorem contDiffOn_of_isWeakCauchyRiemannOn_strip (hp : 2 < p) {ℓ : ℕ∞} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) (W ∩ {x | x.1.im ∈ Icc 0 1}))
    (huW : ∀ z ∈ (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1, (z, u z) ∈ W)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1), J z (u z) * J z (u z) = -1)
    (hR₀ : Function.Involutive R₀) (huR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → R₀ (u s) = u s)
    (hJR₀ : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R₀ (J s (u s) v) = -J s (u s) (R₀ v))
    (hR₁ : Function.Involutive R₁)
    (huR₁ : ∀ s : ℝ, (s + I : ℂ) ∈ Ω → R₁ (u (s + I)) = u (s + I))
    (hJR₁ : ∀ s : ℝ, (s + I : ℂ) ∈ Ω → ∀ v,
      R₁ (J (s + I) (u (s + I)) v) = -J (s + I) (u (s + I)) (R₁ v))
    (h : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1) J η u) :
    ContDiffOn ℝ ℓ u ((Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1) := by
  set S : Set ℂ := (Ω : Set ℂ) ∩ im ⁻¹' Icc 0 1
  -- The rotation `ρ z = i - z` by the angle `π` exchanges the two edges of the strip.
  set ρ : ℂ → ℂ := fun z => I - z
  have hρ (z : ℂ) : ((-1 : ℝ) : ℂ) * z + I = ρ z := by simp [ρ]; ring
  have hρim (z : ℂ) : (ρ z).im = 1 - z.im := by simp [ρ]
  have hρc {n : WithTop ℕ∞} : ContDiff ℝ n ρ := by fun_prop
  have hSρ : ρ ⁻¹' S = ((⟨ρ ⁻¹' Ω, Ω.isOpen.preimage (hρc (n := 0)).continuous⟩ : Opens ℂ) :
      Set ℂ) ∩ im ⁻¹' Icc 0 1 := by
    ext z
    simp only [S, mem_preimage, mem_inter_iff, SetLike.mem_coe, Opens.mem_mk, mem_Icc, hρim]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, by linarith, by linarith⟩
  have hs (s : ℝ) : ρ s = ((-s : ℝ) : ℂ) + I := by simp [ρ]; ring
  set m : ℂ × V → ℂ × V := fun x => (ρ x.1, x.2)
  have hm {n : WithTop ℕ∞} : ContDiff ℝ n m := (hρc.comp contDiff_fst).prodMk contDiff_snd
  have hmW : MapsTo m (m ⁻¹' W ∩ {x | x.1.im ∈ Icc 0 1}) (W ∩ {x | x.1.im ∈ Icc 0 1}) :=
    fun x hx => ⟨hx.1, by
      have := hx.2.out
      simp only [m, mem_ofPred_eq, hρim, mem_Icc] at this ⊢
      constructor <;> linarith⟩
  -- The lower edge of the weak solution `u ∘ ρ` is the upper edge of `u`.
  have hρw : IsWeakCauchyRiemannOn p (ρ ⁻¹' S) (fun z => J (ρ z))
      (fun z x => (-1 : ℝ) • η (ρ z) x) (fun z => u (ρ z)) := by
    simpa only [hρ] using h.comp_real_mul_add (c := -1) (by norm_num) I
      (fun z hz => by simpa only [hρ] using mem_preimage.1 hz)
  have hup := contDiffOn_of_isWeakCauchyRiemannOn_strip_Ico (W := m ⁻¹' W)
    (J := fun z => J (ρ z)) (η := fun z x => (-1 : ℝ) • η (ρ z) x) (u := fun z => u (ρ z))
    (R₀ := R₁) hp (hW.preimage (hm (n := 0)).continuous) (hJ.comp hm.contDiffOn hmW)
    ((hη.comp hm.contDiffOn hmW).const_smul (-1 : ℝ))
    (fun z hz => huW _ (by rw [← hSρ] at hz; exact hz))
    (hSρ ▸ ae_restrict_preimage_I_sub (Ω.isOpen.measurableSet.inter
      (measurableSet_Icc.preimage measurable_im)) hJ2) hR₁
    (fun s hs' => by simpa only [hs] using huR₁ (-s) (hs s ▸ hs'))
    (fun s hs' => by simpa only [hs] using hJR₁ (-s) (hs s ▸ hs'))
    (hSρ ▸ hρw)
  -- Glue the two pieces along the open sets `{t < 1}` and `{0 < t}`.
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  rcases lt_or_eq_of_le hz.2.2 with h1 | h1
  · refine ⟨{w | w.im < 1}, isOpen_lt continuous_im continuous_const, h1, ?_⟩
    exact (contDiffOn_of_isWeakCauchyRiemannOn_strip_Ico hp hW hJ hη huW hJ2 hR₀ huR₀ hJR₀
      h).mono fun w hw => ⟨hw.1.1, hw.1.2.1, hw.2⟩
  · refine ⟨{w | 0 < w.im}, isOpen_lt continuous_const continuous_im, by simp [h1], ?_⟩
    refine (hup.comp hρc.contDiffOn ?_).congr fun w _ => by simp [ρ]
    rintro w ⟨⟨hwΩ, -, hw1⟩, hwpos⟩
    have hw : 0 < w.im := hwpos
    refine ⟨by simpa [ρ] using hwΩ, ?_⟩
    simp only [mem_preimage, hρim, mem_Ico]
    constructor <;> linarith

end TauCeti
