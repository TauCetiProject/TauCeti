/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic

/-!
# Nonemptiness of affine Deligne–Lusztig sets along reductions and reduction paths

Let `H` be a group with an endomorphism `σ` and a subgroup `I` with `σ(I) = I`, and write
`X_w(b) = {g I | g⁻¹ b σ(g) ∈ I w I}`. Let `j : W → H` be a homomorphism from a group `W` with a
length function `ℓ`, an endomorphism `τ` that corresponds to `σ` and involutions `s k`. Suppose that
the double cosets of `j` multiply as for the Iwahori subgroup and the simple reflections of an
Iwahori–Weyl group. This file shows that nonemptiness propagates backwards along the reduction paths
`MonoidHom.HasReductionPath` of the Deligne–Lusztig reduction method: if there is a path from `f` to
`g` and `X_{j(g)}(b)` is nonempty, then `X_{j(f)}(b)` is nonempty. The same holds along the
reductions `MonoidHom.TwistedReduces`, sequences of conjugations that do not increase the length.

The assumptions are the multiplication rules that are used, not the axioms of a Tits system. They
can be checked directly for the Iwahori subgroup of `GL_n`, without a Tits system for the affine
Weyl group. For a Tits system the corresponding statement is
`TauCeti.TitsSystem.affineDeligneLusztigPoints_nonempty_of_hasReductionPath`, which is deduced from
the existence of reduction polynomials.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_mul_mul_map` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_mul`: moving a factor `s` from one side of
  the double coset to the other.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_mul_mul_inv_map`: nonemptiness for
  `s w σ(s)⁻¹` implies nonemptiness for `w`, if `s` shortens `w` or commutes with it up to `σ`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_or_nonempty_of_mul_mul_map`: nonemptiness for
  `s y σ(s)` implies nonemptiness for `y` or for `y σ(s)`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_twistedReduces`: nonemptiness propagates
  backwards along a reduction, a sequence of conjugations none of which increases the length.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_hasReductionPath`: nonemptiness propagates
  backwards along a reduction path.

## References

* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §4.
-/

public section

open DoubleCoset MonoidHom

namespace TauCeti.ADLV

variable {H : Type*} [Group H] {σ : H →* H} {I : Subgroup H} {b s x w : H}

/-- **Moving `σ(s)` to the left.** Suppose that `I ⊆ σ(I)` and `s I x ⊆ I w I`. If the locus of
`x i σ(s)` is nonempty for some `i ∈ I`, then so is the locus of `w`. -/
theorem affineDeligneLusztigPoints_nonempty_of_mul_mul_map (hI : I ≤ I.map σ)
    (h : ∀ j ∈ I, s * j * x ∈ doubleCoset w I I) {i : H} (hi : i ∈ I)
    (hne : (affineDeligneLusztigPoints σ I b (x * i * σ s)).Nonempty) :
    (affineDeligneLusztigPoints σ I b w).Nonempty := by
  obtain ⟨_, hq⟩ := hne
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
  obtain ⟨a, ha, c, hc, hgac⟩ := mem_doubleCoset.1 hg
  obtain ⟨z, hz, rfl⟩ := hI hc
  refine ⟨_, mem_affineDeligneLusztigPoints_iff.2 ⟨g * (s * z)⁻¹, ?_, rfl⟩⟩
  have : σ.twistedConjugate b (g * (s * z)⁻¹) = s * (z * a) * x * i := by
    rw [← twistedConjugate_twistedConjugate, hgac, twistedConjugate_apply]
    simp [mul_assoc]
  rw [this]
  exact mul_mem_doubleCoset_of_mem_right (h _ (mul_mem hz ha)) hi

/-- **Moving `s` to the right.** Suppose that `σ(I) ⊆ I` and `x I σ(s) ⊆ I w I`. If the locus of
`s x` is nonempty, then so is the locus of `w`. -/
theorem affineDeligneLusztigPoints_nonempty_of_mul (hI : Set.MapsTo σ I I)
    (h : ∀ j ∈ I, x * j * σ s ∈ doubleCoset w I I)
    (hne : (affineDeligneLusztigPoints σ I b (s * x)).Nonempty) :
    (affineDeligneLusztigPoints σ I b w).Nonempty := by
  obtain ⟨_, hq⟩ := hne
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
  obtain ⟨a, ha, c, hc, hgac⟩ := mem_doubleCoset.1 hg
  refine ⟨_, mem_affineDeligneLusztigPoints_iff.2 ⟨g * (a * s), ?_, rfl⟩⟩
  have : σ.twistedConjugate b (g * (a * s)) = x * (c * σ a) * σ s := by
    rw [← twistedConjugate_twistedConjugate, hgac, twistedConjugate_apply]
    simp [mul_assoc]
  rw [this]
  exact h _ (mul_mem hc (hI ha))

/-- **Nonemptiness for a `σ`-conjugate.** Let `σ(I) = I`. Suppose that `s⁻¹ I (s w) ⊆ I w I`, or
that `(w σ(s)⁻¹) I σ(s) ⊆ I w I`, or that `s w = w σ(s)`. If the locus of `s w σ(s)⁻¹` is nonempty,
then so is the locus of `w`. For the Iwahori subgroup and a lift `s` of a simple reflection the
first condition holds if `s` shortens `w` from the left, and the second one if `σ(s)` shortens `w`
from the right. -/
theorem affineDeligneLusztigPoints_nonempty_of_mul_mul_inv_map (hI : I.map σ = I)
    (h : (∀ g ∈ I, s⁻¹ * g * (s * w) ∈ doubleCoset w I I) ∨
      (∀ g ∈ I, w * (σ s)⁻¹ * g * σ s ∈ doubleCoset w I I) ∨ s * w = w * σ s)
    (hne : (affineDeligneLusztigPoints σ I b (s * w * (σ s)⁻¹)).Nonempty) :
    (affineDeligneLusztigPoints σ I b w).Nonempty := by
  obtain h | h | h := h
  · refine affineDeligneLusztigPoints_nonempty_of_mul_mul_map hI.ge h (one_mem I) ?_
    rwa [mul_one, map_inv]
  · refine affineDeligneLusztigPoints_nonempty_of_mul (s := s) (x := w * (σ s)⁻¹)
      (fun x hx ↦ hI ▸ Subgroup.mem_map_of_mem σ hx) h ?_
    rwa [← mul_assoc]
  · rwa [h, mul_inv_cancel_right] at hne

/-- **Nonemptiness for an element that is shortened from both sides.** Let `σ(I) ⊆ I`. Suppose that
`σ(s) I σ(s) ⊆ I ∪ I σ(s) I` and `y I σ(s) ⊆ I y σ(s) I`. If the locus of `s y σ(s)` is nonempty,
then the locus of `y` or the locus of `y σ(s)` is nonempty. For the Iwahori subgroup and a lift `s`
of a simple reflection this applies if `s y σ(s)` is longer than `y` by two. -/
theorem affineDeligneLusztigPoints_nonempty_or_nonempty_of_mul_mul_map {y : H}
    (hI : Set.MapsTo σ I I)
    (hs : ∀ i ∈ I, σ s * i * σ s ∈ I ∨ σ s * i * σ s ∈ doubleCoset (σ s) I I)
    (hy : ∀ i ∈ I, y * i * σ s ∈ doubleCoset (y * σ s) I I)
    (hne : (affineDeligneLusztigPoints σ I b (s * y * σ s)).Nonempty) :
    (affineDeligneLusztigPoints σ I b y).Nonempty ∨
      (affineDeligneLusztigPoints σ I b (y * σ s)).Nonempty := by
  obtain ⟨_, hq⟩ := hne
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
  obtain ⟨a, ha, c, hc, hgac⟩ := mem_doubleCoset.1 hg
  have heq : σ.twistedConjugate b (g * (a * s)) = y * (σ s * (c * σ a) * σ s) := by
    rw [← twistedConjugate_twistedConjugate, hgac, twistedConjugate_apply]
    simp [mul_assoc]
  obtain h | h := hs _ (mul_mem hc (hI ha))
  · refine .inl ⟨_, mem_affineDeligneLusztigPoints_iff.2 ⟨g * (a * s), ?_, rfl⟩⟩
    rw [heq]
    exact mul_mem_doubleCoset_of_mem_right (mem_doubleCoset_self _ _ y) h
  · refine .inr ⟨_, mem_affineDeligneLusztigPoints_iff.2 ⟨g * (a * s), ?_, rfl⟩⟩
    obtain ⟨i, hi, j, hj, h⟩ := mem_doubleCoset.1 h
    rw [heq, h, ← mul_assoc, ← mul_assoc]
    exact mul_mem_doubleCoset_of_mem_right (hy i hi) hj

section Homomorphism

variable {W κ : Type*} [Group W] {τ : W →* W} {ℓ : W → ℕ} {s : κ → W} {j : W →* H}
  (hI : I.map σ = I) (hj : ∀ w, σ (j w) = j (τ w)) (hs : ∀ k, s k * s k = 1)
  (hleft : ∀ k w, ℓ w < ℓ (s k * w) →
    ∀ g ∈ I, j (s k) * g * j w ∈ doubleCoset (j (s k * w)) I I)
  (hright : ∀ k w, ℓ w < ℓ (w * τ (s k)) →
    ∀ g ∈ I, j w * g * j (τ (s k)) ∈ doubleCoset (j (w * τ (s k))) I I)

include hI hj hs hleft hright

/-- A single conjugation by an involution `s k` which shortens `f` from the left, or for which
`τ(s k)` shortens `f` from the right, or for which `s k * f = f * τ (s k)`. -/
private theorem nonempty_of_mul_mul_inv {k : κ} {f : W}
    (h : ℓ (s k * f) < ℓ f ∨ ℓ (f * τ (s k)) < ℓ f ∨ s k * f = f * τ (s k))
    (hne : (affineDeligneLusztigPoints σ I b (j (s k * f * (τ (s k))⁻¹))).Nonempty) :
    (affineDeligneLusztigPoints σ I b (j f)).Nonempty := by
  have hinv : (s k)⁻¹ = s k := inv_eq_of_mul_eq_one_left (hs k)
  have hτinv : (τ (s k))⁻¹ = τ (s k) := by rw [← map_inv, hinv]
  have hl : s k * (s k * f) = f := by rw [← mul_assoc, hs, one_mul]
  have hr : f * τ (s k) * τ (s k) = f := by rw [mul_assoc, ← map_mul, hs, map_one, mul_one]
  refine affineDeligneLusztigPoints_nonempty_of_mul_mul_inv_map (s := j (s k)) hI ?_
    (by rwa [hj, ← map_mul, ← map_inv, ← map_mul])
  refine h.imp (fun h ↦ ?_) (.imp (fun h ↦ ?_) fun h ↦ by rw [hj, ← map_mul, h, map_mul])
  · simpa only [hl, ← map_mul, ← map_inv, hinv] using hleft k (s k * f) (by rwa [hl])
  · simpa only [hj, hr, ← map_mul, ← map_inv, hτinv] using
      hright k (f * τ (s k)) (by rwa [hr])

/-- **Nonemptiness propagates backwards along reductions.** Let `σ(I) = I`, and let `j : W → H` be a
homomorphism that intertwines an endomorphism `τ` of `W` with `σ`. Let `s k` be involutions in `W`
and let `ℓ` be a function on `W`, with the following properties.

* `hleft`, `hright`: `j(s k) I j(w) ⊆ I j(s k w) I` if `ℓ(s k w) > ℓ(w)`, and
  `j(w) I j(τ(s k)) ⊆ I j(w τ(s k)) I` if `ℓ(w τ(s k)) > ℓ(w)`.
* `hexch`: if `ℓ(s k w τ(s k)⁻¹) ≤ ℓ(w)`, then `s k` lowers the length of `w` from the left, or
  `τ(s k)` lowers it from the right, or `s k w = w τ(s k)`.

If `f` reduces to `g` by `τ`-conjugations with the `s k`, none of which increases the length, and
the locus of `b` and `j(g)` is nonempty, then so is the locus of `b` and `j(f)`. -/
theorem affineDeligneLusztigPoints_nonempty_of_twistedReduces
    (hexch : ∀ k w, ℓ (s k * w * (τ (s k))⁻¹) ≤ ℓ w →
      ℓ (s k * w) < ℓ w ∨ ℓ (w * τ (s k)) < ℓ w ∨ s k * w = w * τ (s k))
    {f g : W} (h : τ.TwistedReduces ℓ s f g)
    (hg : (affineDeligneLusztigPoints σ I b (j g)).Nonempty) :
    (affineDeligneLusztigPoints σ I b (j f)).Nonempty := by
  rw [twistedReduces_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hg
  | head hstep _ ih =>
    obtain ⟨k, rfl, hle⟩ := twistedReductionStep_iff.1 hstep
    exact nonempty_of_mul_mul_inv hI hj hs hleft hright (hexch k _ hle) ih

/-- **Nonemptiness propagates backwards along reduction paths.** Let `σ(I) = I`, and let
`j : W → H` be a homomorphism that intertwines an endomorphism `τ` of `W` with `σ`. Let `s k` be
involutions in `W` and let `ℓ` be a function on `W`, with the following properties.

* `hleft`, `hright`: `j(s k) I j(w) ⊆ I j(s k w) I` if `ℓ(s k w) > ℓ(w)`, and
  `j(w) I j(τ(s k)) ⊆ I j(w τ(s k)) I` if `ℓ(w τ(s k)) > ℓ(w)`.
* `hmeet`: `j(t) I j(t)` meets `I j(t) I` for `t = τ(s k)`.
* `hexch`: if `ℓ(s k w τ(s k)⁻¹) = ℓ(w)`, then `s k` lowers the length of `w` from the left, or
  `τ(s k)` lowers it from the right, or `s k w = w τ(s k)`.

If there is a reduction path from `f` to `g` and the locus of `b` and `j(g)` is nonempty, then so is
the locus of `b` and `j(f)`. -/
theorem affineDeligneLusztigPoints_nonempty_of_hasReductionPath
    (hmeet : ∀ k, ∃ g ∈ I, j (τ (s k)) * g * j (τ (s k)) ∈ doubleCoset (j (τ (s k))) I I)
    (hexch : ∀ k w, ℓ (s k * w * (τ (s k))⁻¹) = ℓ w →
      ℓ (s k * w) < ℓ w ∨ ℓ (w * τ (s k)) < ℓ w ∨ s k * w = w * τ (s k))
    {n : ℕ} {f g : W} (h : τ.HasReductionPath ℓ s n f g)
    (hg : (affineDeligneLusztigPoints σ I b (j g)).Nonempty) :
    (affineDeligneLusztigPoints σ I b (j f)).Nonempty := by
  have hs' (k w) : s k * (s k * w) = w := by rw [← mul_assoc, hs, one_mul]
  induction h with
  | refl => exact hg
  | conj k hk _ ih =>
    exact nonempty_of_mul_mul_inv hI hj hs hleft hright (hexch k _ hk) (ih hg)
  | conj_of_lt k hk _ _ ih =>
    exact nonempty_of_mul_mul_inv hI hj hs hleft hright (.inl (by omega)) (ih hg)
  | @mul _ f _ k hk hk' _ ih =>
    obtain ⟨i, hi, hi'⟩ := hmeet k
    refine affineDeligneLusztigPoints_nonempty_of_mul_mul_map (s := j (s k)) (x := j (s k * f))
      hI.ge ?_ hi ?_
    · simpa only [hs'] using hleft k (s k * f) (by rw [hs']; omega)
    · -- `s f` is longer than `s f τ(s)`, and `τ(s) i τ(s)` lies in `I τ(s) I`.
      have hx : s k * f * (τ (s k))⁻¹ * τ (s k) = s k * f := inv_mul_cancel_right _ _
      obtain ⟨a, ha, c, hc, hac⟩ := mem_doubleCoset.1 hi'
      have hmem := mul_mem_doubleCoset_of_mem_right
        (hright k (s k * f * (τ (s k))⁻¹) (by rw [hx]; omega) a ha) hc
      rw [hx] at hmem
      have heq : j (s k * f) * i * σ (j (s k)) =
          j (s k * f * (τ (s k))⁻¹) * a * j (τ (s k)) * c := by
        rw [hj]
        calc _ = j (s k * f * (τ (s k))⁻¹) * (j (τ (s k)) * i * j (τ (s k))) := by
              nth_rw 1 [← hx]
              simp only [map_mul, mul_assoc]
          _ = _ := by rw [hac]; simp only [mul_assoc]
      rw [heq, affineDeligneLusztigPoints_congr σ b (doubleCoset_eq_of_mem hmem)]
      exact ih hg

end Homomorphism

end TauCeti.ADLV
