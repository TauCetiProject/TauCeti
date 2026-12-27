/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Period

/-!
# The index of a finite flat cover of a curve

Let `X` and `Y` be proper families of curves over a base `S`, and let `π : X ⟶ Y` be a finite
flat morphism over `S` of constant rank `n`. The inverse image `π⁻¹ D` of a relative effective
Cartier divisor `D` on `Y` over `S` is a relative effective Cartier divisor on `X` over `S`,
because `π` is flat, and it has degree `n · deg D` over `S`, because `π⁻¹ D ⟶ D` is finite flat
of rank `n` (`AlgebraicGeometry.Scheme.IdealSheafData.finrank_comap_subschemeι_comp`). So the
degrees of the `S`-rational effective divisors on `Y`, multiplied by `n`, are degrees of
`S`-rational effective divisors on `X`, and

`index(X) ∣ n · index(Y)`

(`TauCeti.AlgebraicGeometry.curveIndex_dvd_mul_curveIndex_of_finrank_eq`).

In particular, a cover of degree `n` of a curve of index one, such as `ℙ¹_k` or any smooth curve
with a rational point (`TauCeti.AlgebraicGeometry.curveIndex_eq_one_of_comp_eq_id`), has index
dividing `n`. If the `curveIndexSubgroup` of a cover of rank `n`, the integer combinations of
degrees of `S`-rational effective divisors (such as the degree of a difference of two of them),
contains an integer prime to `n`, then the index of the cover divides that of the base
(`TauCeti.AlgebraicGeometry.curveIndex_dvd_curveIndex_of_finrank_eq_of_coprime`), so a cover of a
curve of index one with such a degree has index one.
For a hyperelliptic curve over a field `k`, a double cover `π : X ⟶ ℙ¹_k`, this says that a
rational divisor of odd degree, written as a difference of effective ones, forces index one: the
fibres of `π` over rational points are rational divisors of degree two.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 8, for the index of a curve.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.3, for the degree of the inverse
  image of a divisor along a finite morphism of curves.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
  [IsProper f] [RelativeDimensionLE 1 f] [IsProper g] [RelativeDimensionLE 1 g]
  (π : X ⟶ Y) [IsFinite π] [Flat π]

/-- **The index of a finite flat cover.** Let `π : X ⟶ Y` be a finite flat morphism of constant
rank `n` between proper families of curves over `S`. Then the index of `X` divides `n` times the
index of `Y`: the inverse image of an `S`-rational effective divisor of degree `d` on `Y` is an
`S`-rational effective divisor of degree `n * d` on `X`. -/
theorem curveIndex_dvd_mul_curveIndex_of_finrank_eq (hπ : π ≫ g = f) {n : ℕ}
    (hn : ∀ y, π.finrank y = n) : curveIndex f ∣ n * curveIndex g := by
  -- The divisors over `S` live on `S ×_S X` and `S ×_S Y`; `π'` is `π` between these models.
  let π' : pullback (𝟙 S) f ⟶ pullback (𝟙 S) g :=
    pullback.map _ _ _ _ (𝟙 S) π (𝟙 S) (by simp) (by simp [hπ])
  have H : IsPullback (pullback.snd (𝟙 S) f) π' π (pullback.snd (𝟙 S) g) :=
    .of_horiz_isIso ⟨by simp [π']⟩
  have : Flat π' := MorphismProperty.of_isPullback (P := @Flat) H ‹_›
  have : IsFinite π' := MorphismProperty.of_isPullback (P := @IsFinite) H ‹_›
  have hn' (y : ↥(pullback (𝟙 S) g)) : π'.finrank y = n :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ H y).trans (hn _)
  have hfst : π' ≫ pullback.fst (𝟙 S) g = pullback.fst (𝟙 S) f := by simp [π']
  have hle : curveIndexSubgroup g ≤
      (curveIndexSubgroup f).comap (AddMonoidHom.mulLeft (n : ℤ)) := by
    rw [curveIndexSubgroup_le_iff]
    rintro d ⟨⟨D, hD⟩, hd⟩
    have hrel : Scheme.IdealSheafData.IsRelativeEffectiveCartier D (pullback.fst (𝟙 S) g) :=
      (mem_relativeEffectiveCartierSubfunctor_obj_iff g).1 hD
    have : Flat (D.subschemeι ≫ pullback.fst (𝟙 S) g) := hrel.flat
    have : IsFinite (D.subschemeι ≫ pullback.fst (𝟙 S) g) := hrel.isFinite
    have hcomap := hrel.comap_of_flat π'
    have hdeg := D.finrank_comap_subschemeι_comp (pullback.fst (𝟙 S) g) π' hn'
    rw [hfst] at hcomap hdeg
    rw [AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft, ← Nat.cast_mul]
    refine natCast_mem_curveIndexSubgroup f
      ⟨⟨D.comap π', (mem_relativeEffectiveCartierSubfunctor_obj_iff f).2 hcomap⟩, ?_⟩
    rw [mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff] at hd ⊢
    exact funext fun s ↦ (hdeg s).trans (congrArg (n * ·) (congrFun hd s))
  have h := hle ((curveIndex_dvd_iff g).1 dvd_rfl)
  rw [AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft, ← Nat.cast_mul,
    ← curveIndex_dvd_iff] at h
  exact Int.natCast_dvd_natCast.mp h

/-- **A divisor of degree prime to the rank.** Let `π : X ⟶ Y` be a finite flat morphism of
constant rank `n` between proper families of curves over `S`. If some `d ∈ curveIndexSubgroup f`,
an integer combination of degrees of relative effective Cartier divisors on `X` over `S`, is prime
to `n`, then the index of `X` divides the index of `Y`. In particular, if `Y` has index one, for
instance `Y = ℙ¹_k` over a field `k`, then so has `X`; for a double cover of `ℙ¹_k`, a rational
divisor of odd degree, written as a difference of effective ones, suffices. -/
theorem curveIndex_dvd_curveIndex_of_finrank_eq_of_coprime (hπ : π ≫ g = f) {n : ℕ}
    (hn : ∀ y, π.finrank y = n) {d : ℤ} (h : d ∈ curveIndexSubgroup f)
    (hd : IsCoprime d n) : curveIndex f ∣ curveIndex g := by
  have hmul : (curveIndex f : ℤ) ∣ n * curveIndex g := mod_cast
    curveIndex_dvd_mul_curveIndex_of_finrank_eq f g π hπ hn
  exact Int.natCast_dvd_natCast.mp
    ((hd.of_isCoprime_of_dvd_left ((curveIndex_dvd_iff f).2 h)).dvd_of_dvd_mul_left hmul)

end

end TauCeti.AlgebraicGeometry
