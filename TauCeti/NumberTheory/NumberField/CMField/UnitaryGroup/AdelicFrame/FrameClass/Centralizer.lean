/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.FrameClass

/-!
# Rational centralisers of points with matching classes

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`. A
rational point `γ ∈ U(J)` is embedded in the adelic unitary group `G(s)` as `x⁻¹ γ x`. This file
compares the embeddings of rational points of two spaces, and of their centralisers, when the
classes of the points (`TauCeti.FrameClass`) are related.

For two spaces of the same signs, a rational isometry carrying one point to the other becomes
conjugation by an element of `G(s)`
(`TauCeti.FramedHermitianSpace.exists_rationalEmbedding_eq_conj`).
For spaces of different signs only the finite components can be compared. If the classes differ by
some `u ∈ GL_n(𝔸_f)` that commutes with the centraliser of the point, then an element of
`G_f` conjugates the finite embedding of the one centraliser to that of the other. This is the
situation for classes matched by a change of signs at infinity, and it lets the finite parts of the
two orbital integrals be compared.

## Main results

* `TauCeti.FramedHermitianSpace.exists_map_finiteRationalEmbedding_centralizer_eq`: centralisers of
  points of two spaces, at the finite places.

## Attribution

Adapted from `New.Space.map_embFin_centralizer_eq` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField Subgroup
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s s' : ι → ℤˣ}

/-- Let `k = x_f⁻¹ z u x'_f`, where `u` commutes with `a ∈ GL_n(E)`. The finite frame of `V` carries
`z a z⁻¹` to the conjugate by `k` of what the finite frame of `V'` carries `a` to. -/
private theorem inv_frame_snd_mul_conj_mul_frame_snd (V : FramedHermitianSpace E s)
    (V' : FramedHermitianSpace E s') {u : GL ι 𝔸ᶠ[E]} {a : GL ι E}
    (ha : Commute (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a) u) {z : GL ι E}
    {k : GL ι 𝔸ᶠ[E]}
    (hk : V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * (u * V'.frame.2) = k) :
    V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (z * a * z⁻¹) * V.frame.2 =
      k * (V'.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a * V'.frame.2) * k⁻¹ := by
  have h_u : u * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a * u⁻¹ =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a := by
    rw [← ha.eq, mul_inv_cancel_right]
  simp only [← hk, map_mul, map_inv]
  conv_lhs => rw [← h_u]
  group

/-- **Centralisers with the same class.** Let `γ` be a rational point of `V` and `y` a rational
point of `V' = (J', x')`, where `V` and `V'` may have different signs. Suppose that `γ` has the
class of `(u x'_f, y)` for some `u ∈ GL_n(𝔸_f)` commuting with the centraliser of `y` in `GL_n(E)`.
Then some `h ∈ G_f` conjugates the finite rational embedding of `y` to that of `γ`, and the image in
`G_f` of the rational centraliser of `y` to that of the rational centraliser of `γ`. -/
theorem exists_map_finiteRationalEmbedding_centralizer_eq (V : FramedHermitianSpace E s)
    (V' : FramedHermitianSpace E s') {γ : unitaryGroupOf V.gram} {y : unitaryGroupOf V'.gram}
    {u : GL ι 𝔸ᶠ[E]} (hu : ∀ a : GL ι E, Commute (y : GL ι E) a →
      Commute (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a) u)
    (h : V.frameClass γ = .mk (u * V'.frame.2) y) :
    ∃ h : finiteAdelicUnitaryGroup E ι,
      V.finiteRationalEmbedding γ = h * V'.finiteRationalEmbedding y * h⁻¹ ∧
        (centralizer {γ}).map V.finiteRationalEmbedding =
          ((centralizer {y}).map V'.finiteRationalEmbedding).map (MulAut.conj h).toMonoidHom := by
  rw [frameClass_def, FrameClass.mk_eq_mk_iff] at h
  obtain ⟨z, hz, hγ⟩ := h
  let k : finiteAdelicUnitaryGroup E ι := ⟨_, hz⟩
  have h_conj (a : GL ι E) (ha : Commute (y : GL ι E) a) :
      V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (z * a * z⁻¹) * V.frame.2 =
        k * (V'.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a * V'.frame.2) *
          (k : GL ι 𝔸ᶠ[E])⁻¹ :=
    V.inv_frame_snd_mul_conj_mul_frame_snd V' (hu a ha) rfl
  have h_map (a : unitaryGroupOf V'.gram) (ha : Commute (y : GL ι E) a) (b : unitaryGroupOf V.gram)
      (hb : z * a * z⁻¹ = (b : GL ι E)) :
      V.finiteRationalEmbedding b = k * V'.finiteRationalEmbedding a * k⁻¹ :=
    Subtype.ext <| by
      rw [coe_finiteRationalEmbedding, ← hb, h_conj a ha, Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv, coe_finiteRationalEmbedding]
  refine ⟨k, h_map y (Commute.refl _) γ hγ, ?_⟩
  ext v
  simp only [Subgroup.mem_map, mem_centralizer_singleton_iff, exists_exists_and_eq_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    -- `z⁻¹ b z` commutes with `y`, and is an isometry of `J'` as its finite conjugate is unitary
    let a : GL ι E := z⁻¹ * b * z
    have hza : z * a * z⁻¹ = b := by simp only [a]; group
    have ha : Commute (y : GL ι E) a := by
      have hb' : Commute (γ : GL ι E) b := (congrArg Subtype.val hb).symm
      rwa [← hγ, ← hza, Commute.conj_iff] at hb'
    have ha_mem : a ∈ unitaryGroupOf V'.gram := by
      rw [mem_unitaryGroupOf_iff, ← V'.inv_frame_snd_mul_map_mul_frame_snd_mem_iff V']
      have h_eq := h_conj a ha
      rw [hza, ← coe_finiteRationalEmbedding, eq_mul_inv_iff_mul_eq,
        ← inv_mul_eq_iff_eq_mul] at h_eq
      rw [← h_eq]
      exact mul_mem (inv_mem k.property) (mul_mem (V.finiteRationalEmbedding b).property k.property)
    exact ⟨⟨a, ha_mem⟩, Subtype.ext ha.eq.symm, (h_map ⟨a, ha_mem⟩ ha b hza).symm⟩
  · rintro ⟨a, ha, rfl⟩
    have ha' : Commute (y : GL ι E) a := (congrArg Subtype.val ha).symm
    have hb_mem : z * a * z⁻¹ ∈ unitaryGroupOf V.gram := by
      rw [mem_unitaryGroupOf_iff, ← V.inv_frame_snd_mul_map_mul_frame_snd_mem_iff V, h_conj a ha',
        ← coe_finiteRationalEmbedding]
      exact mul_mem (mul_mem k.property (V'.finiteRationalEmbedding a).property)
        (inv_mem k.property)
    have hb : Commute (γ : GL ι E) (z * a * z⁻¹) := by rwa [← hγ, Commute.conj_iff]
    exact ⟨⟨_, hb_mem⟩, Subtype.ext hb.eq.symm, h_map a ha' ⟨_, hb_mem⟩ rfl⟩

end TauCeti.FramedHermitianSpace
