/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.FrameClass
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj

/-!
# Rational centralisers of points with matching classes

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`. A
rational point `γ ∈ U(J)` is embedded in the adelic unitary group `G(s)` as `x⁻¹ γ x`. This file
compares the embeddings of rational points of two spaces, and of their centralisers, when the
classes of the points (`TauCeti.FrameClass`) are related.

For two spaces of the same signs, a rational isometry carrying one point to the other becomes
conjugation by an element of `G(s)`. For spaces of different signs only the finite components can be
compared. If the classes differ by some `u ∈ GL_n(𝔸_f)` that commutes with the centraliser of the
point, then an element of `G_f` conjugates the finite embedding of the one centraliser to that of
the other. This is the situation for classes matched by a change of signs at infinity, and it lets
the finite parts of the two orbital integrals be compared.

The orbital integral at `γ` is an integral over the quotient of `G(s)` by the embedded centraliser.
An orbit cutoff for this quotient can be taken from `G_f`, as the finite component is injective on
rational points.

## Main results

* `TauCeti.FramedHermitianSpace.exists_rationalEmbedding_eq_conj`: rational isometries become
  conjugations.
* `TauCeti.FramedHermitianSpace.exists_map_finiteRationalEmbedding_centralizer_eq`: centralisers of
  points of two spaces, at the finite places.
* `TauCeti.FramedHermitianSpace.isOrbitCutoff_comp_finitePart`: orbit cutoffs from the finite part.

## Attribution

Adapted from `New.Space.exists_x_eq_and_ratEmbed_conj_eq` in `src/Lib/Adelic/Landherr.lean`, and
from `New.Space.map_embFin_centralizer_eq` and `New.Space.isCutoff_centralizer_of_ratEmbed_conj` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open MeasureTheory Matrix NumberField Subgroup
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s s' : ι → ℤˣ}

/-- **Rational isometries become conjugations.** Let `V = (J, x)` and `W = (J', x')` have the same
signs, and let `z* J z = J'` for some `z ∈ GL_n(E)`. There is `g ∈ G(s)` such that the rational
embeddings of `γ ∈ U(J)` and `δ ∈ U(J')` with `γ = z δ z⁻¹` are conjugate by `g`. -/
theorem exists_rationalEmbedding_eq_conj (V W : FramedHermitianSpace E s) {z : GL ι E}
    (hz : star (z : Matrix ι ι E) * V.gram * z = W.gram) :
    ∃ g : adelicUnitaryGroup E s, ∀ (γ : unitaryGroupOf V.gram) (δ : unitaryGroupOf W.gram),
      z * δ * z⁻¹ = (γ : GL ι E) →
        V.rationalEmbedding γ = g * W.rationalEmbedding δ * g⁻¹ := by
  have h_fin := V.inv_frame_snd_mul_map_mul_frame_snd_mem_iff W |>.2 hz
  have h_inf : V.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) z *
      W.frame.1 ∈ infiniteAdelicUnitaryGroup E s := by
    have h := V.conjTranspose_inv_mul_mul_of_star_mul V.star_mul_gram_mul_fst
      (z : Matrix ι ι E) z
    rw [← star_eq_conjTranspose z.val, hz, ← star_eq_conjTranspose, ← coe_units_inv,
      ← GeneralLinearGroup.val_map_apply, ← Units.val_mul] at h
    rw [infiniteAdelicUnitaryGroup, mem_unitaryGroupOf_iff, Units.val_mul _ W.frame.1, star_mul]
    refine Eq.trans ?_ W.star_mul_gram_mul_fst
    rw [← h]
    simp only [Matrix.mul_assoc]
  refine ⟨⟨(_, _), h_inf, h_fin⟩, fun γ δ h ↦ Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_rationalEmbedding,
    coe_rationalEmbedding, ← h]
  simp only [map_mul, map_inv, Prod.mk_mul_mk, Prod.inv_mk, Prod.mk.injEq]
  constructor <;> group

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

/-- **Orbit cutoffs from the finite part.** Let `H` be a subgroup of `U(J)`. An orbit cutoff `β` on
`G_f` for the counting measure of the finite rational embedding of `H` gives the orbit cutoff
`x ↦ β (x_f)` on `G(s)` for the counting measure of the rational embedding of `H`. -/
theorem isOrbitCutoff_comp_finitePart (V : FramedHermitianSpace E s)
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableSpace (finiteAdelicUnitaryGroup E ι)] [BorelSpace (finiteAdelicUnitaryGroup E ι)]
    {H : Subgroup (unitaryGroupOf V.gram)} {β : finiteAdelicUnitaryGroup E ι → ℝ≥0∞}
    (hβ : IsOrbitCutoff (Measure.count : Measure (H.map V.finiteRationalEmbedding)) β) :
    IsOrbitCutoff (Measure.count : Measure (H.map V.rationalEmbedding))
      (β ∘ adelicUnitaryGroup.finitePart E s) := by
  have h_comp : (adelicUnitaryGroup.finitePart E s).comp V.rationalEmbedding =
      V.finiteRationalEmbedding := MonoidHom.ext V.finitePart_rationalEmbedding
  rw [← h_comp, ← Subgroup.map_map] at hβ
  refine hβ.comp_monoidHom (by fun_prop) ?_
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
  simp only [finitePart_rationalEmbedding] at hab
  rw [V.finiteRationalEmbedding_injective hab]

end TauCeti.FramedHermitianSpace
