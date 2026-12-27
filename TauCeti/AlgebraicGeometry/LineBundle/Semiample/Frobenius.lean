/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.LineBundle
import TauCeti.AlgebraicGeometry.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Frobenius

/-!
# Semiampleness in positive characteristic: thickenings and perfection

Let `X` be a scheme of characteristic `p`, with absolute Frobenius `F`, and let `a` be a line-bundle
class on `X`. Pullback along `F ^ n` is `a ↦ a ^ p ^ n`, and semiampleness does not distinguish `a`
from its positive powers. So semiampleness of `a` is insensitive to modifications of `X` that are
undone by a power of Frobenius.

The first such modification is thickening a closed subscheme. The pullback of an ideal sheaf `I`
along `F ^ n` is contained in `I ^ p ^ n`, so `F ^ n` maps `V(I ^ p ^ n)` to `V(I)`. If `a` is
globally generated on `V(I)`, then `a ^ p ^ n` is globally generated on `V(I ^ p ^ n)`. Hence a
class semiample on `V(I)` is semiample on every `V(J)` with `I ^ n ≤ J` for some `n`. This fails in
characteristic zero: a line bundle on a thickening of an elliptic curve can be trivial on the curve
without being torsion.

The second is passing to the perfection, the limit of the tower `⋯ ⟶ X ⟶ X` of absolute Frobenius
morphisms: if `X` is quasi-compact and quasi-separated, `a` is semiample exactly when its pullback
to the perfection is.

## Main results

All are in the namespace `TauCeti.AlgebraicGeometry.LineBundleClass`.

* `IsSemiample.pullback_subschemeι_of_pow_le`: a class semiample on `V(I)` is semiample on `V(J)` if
  `J` contains a power of `I`.
* `isSemiample_pullback_subschemeι_pow_iff`: for `n ≠ 0`, semiampleness on `V(I)` and on
  `V(I ^ n)` agree.
* `isSemiample_pullback_subschemeι_iff_of_isNilpotent`: for nilpotent `I`, a class is semiample
  exactly when it is semiample on `V(I)`.
* `isSemiample_pullback_fromPerfectionStage_iff`: on a quasi-compact quasi-separated scheme, a class
  is semiample exactly when its pullback to the perfection is.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. 149 (1999), 253–286.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §3 and §8.4.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
  {I J : X.IdealSheafData} {a : LineBundleClass X}

include hX

/-- If `a` is globally generated on `V(I)` and `I ^ p ^ n ≤ J`, then `a ^ p ^ n` is globally
generated on `V(J)`. -/
theorem IsGloballyGenerated.pullback_subschemeι_pow_of_pow_le {n : ℕ} (hIJ : I ^ p ^ n ≤ J)
    (h : (LineBundleClass.pullback I.subschemeι a).IsGloballyGenerated) :
    (LineBundleClass.pullback J.subschemeι (a ^ p ^ n)).IsGloballyGenerated := by
  have hF : I ≤ J.map (X.iterateFrobenius p hX n) :=
    IdealSheafData.le_map_iff_comap_le.mpr ((I.comap_iterateFrobenius_le_pow hX n).trans hIJ)
  have := h.pullback (IdealSheafData.subschemeMap J I (X.iterateFrobenius p hX n) hF)
  rwa [pullback_comp, IdealSheafData.subschemeMap_subschemeι, ← pullback_comp,
    pullback_iterateFrobenius] at this

/-- If `a` is semiample on `V(I)`, then it is semiample on `V(J)` for every ideal sheaf `J`
containing a power of `I`. -/
theorem IsSemiample.pullback_subschemeι_of_pow_le {n : ℕ} (hIJ : I ^ n ≤ J)
    (h : (LineBundleClass.pullback I.subschemeι a).IsSemiample) :
    (LineBundleClass.pullback J.subschemeι a).IsSemiample := by
  obtain ⟨m, hm, hgen⟩ := isSemiample_iff.mp h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [← pullback_pow] at hgen
  refine .of_pow (Nat.mul_pos hm (Nat.pow_pos (n := n) hp.le)) ?_
  rw [← pullback_pow, pow_mul]
  exact (hgen.pullback_subschemeι_pow_of_pow_le hX
    ((IdealSheafData.pow_le_pow_right I (Nat.lt_pow_self hp).le).trans hIJ)).isSemiample

/-- Semiampleness on a closed subscheme `V(I)` is the same as semiampleness on its thickening
`V(I ^ n)`, for `n ≠ 0`. -/
theorem isSemiample_pullback_subschemeι_pow_iff {n : ℕ} (hn : n ≠ 0) :
    (LineBundleClass.pullback (I ^ n).subschemeι a).IsSemiample ↔
      (LineBundleClass.pullback I.subschemeι a).IsSemiample :=
  ⟨fun h ↦ h.pullback_subschemeι_of_pow_le hX (n := 1) ((pow_one _).trans_le (I.pow_le_self hn)),
    fun h ↦ h.pullback_subschemeι_of_pow_le hX le_rfl⟩

/-- For a nilpotent ideal sheaf `I`, a class is semiample on `V(I)` exactly when it is semiample. -/
theorem isSemiample_pullback_subschemeι_iff_of_isNilpotent (hI : IsNilpotent I) :
    (LineBundleClass.pullback I.subschemeι a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback _⟩
  obtain ⟨n, hn⟩ := hI
  exact (isSemiample_pullback_iff_of_isIso (⊥ : X.IdealSheafData).subschemeι).mp
    (h.pullback_subschemeι_of_pow_le hX hn.le)

/-- **Semiampleness can be tested on the perfection.** On a quasi-compact quasi-separated scheme `X`
of characteristic `p`, a class is semiample exactly when its pullback to the perfection of `X`,
along the projection to any stage `n` of the Frobenius tower, is semiample. -/
@[simp]
theorem isSemiample_pullback_fromPerfectionStage_iff [CompactSpace X] [QuasiSeparatedSpace X]
    {n : ℕ} :
    (LineBundleClass.pullback (X.fromPerfectionStage p hX n) a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback _⟩
  obtain ⟨m, hm, hgen⟩ := isSemiample_iff.mp h
  rw [← pullback_pow, isGloballyGenerated_pullback_fromPerfectionStage_iff] at hgen
  obtain ⟨k, hk⟩ := hgen
  rw [pullback_iterateFrobenius, ← pow_mul] at hk
  exact isSemiample_iff.mpr ⟨_, Nat.mul_pos hm (Nat.pow_pos (Fact.out : p.Prime).pos), hk⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
