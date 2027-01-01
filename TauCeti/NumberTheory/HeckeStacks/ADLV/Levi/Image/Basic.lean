/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.TwistedProduct
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Images of the affine Deligne–Lusztig sets of a Levi subgroup

Let `X_w(b) ⊆ H ⧸ I` be the affine Deligne–Lusztig point locus `affineDeligneLusztigPoints σ I b w`
of a group `H` with an endomorphism `σ` and a subgroup `I`. Let `L` be a subgroup with an
endomorphism `σL` which is the restriction of `σ`, and let `x` be an element such that
`w₀ = x⁻¹ * w * σ x` lies in `L`. Put `K = L ∩ x⁻¹ I x`, and suppose that `σ(I) = I` and
`σL(K) = K`; several results only need one of the inclusions. The model is the loop group of a
reductive group with an Iwahori subgroup `I`, and a `P`-alcove element `w` for a parabolic subgroup
`P` with Levi subgroup `x L x⁻¹`. This file describes `X_w(b)` by the loci of `L`.

The map `y K ↦ y x⁻¹ I` from `L ⧸ K` to `H ⧸ I` is injective. If `c ∈ L` and
`g ∈ H` satisfy `g * c * (σ g)⁻¹ = b`, then this map followed by the translation by `g` sends the
locus `X^L_{w₀}(c)` into `X_w(b)`. It is equivariant for the homomorphism `a ↦ g * a * g⁻¹` between
the `σ`-centralizers `J_c ⊆ L` of `c` and `J_b ⊆ H` of `b`.

Let `J = x L x⁻¹ ∩ I`, and consider the comparison map `I ×^J (J w σ(J)) → I w σ(I)`.

* If it is surjective, then `X_w(b)` is the union of the `J_b`-translates of the images for the
  different `σ`-conjugacy classes of `L` which map to the class of `b`. All these classes are
  needed, because a class of `H` can contain several classes of `L` with nonempty loci.
* If any two elements of `J w σ(J)` which are `σ`-conjugate under `I` are `σ`-conjugate under `J`,
  then the translates of the images for two different classes of `L` are disjoint, and two points of
  `X^L_{w₀}(c)` whose images lie in the same `J_b`-orbit lie in the same `J_c`-orbit.
  `TwistedProduct.exists_mul_mul_inv_eq_of_toCell_eq` proves this condition for groups `I` with an
  Iwahori factorization whose three factors are mapped by `a ↦ w * σ a * w⁻¹` into the corresponding
  subgroups of `H`.
* If it is injective, then `j ∈ J_b` carries a point of the image of `X^L_{w₀}(c)` to another one
  only if it comes from an element of `J_c`.

Under the first two conditions the `J_b`-orbits on `X_w(b)` correspond bijectively to the
`J_c`-orbits on the loci `X^L_{w₀}(c)`, where `c` runs through representatives of the classes.

## Main definitions

* `TauCeti.ADLV.leviLevel`: the subgroup `K = L ∩ x⁻¹ I x` of `L`.
* `TauCeti.ADLV.leviMap`: the map `L ⧸ K → H ⧸ I`.
* `TauCeti.ADLV.leviHom`: the equivariant map `X^L_{w₀}(c) → X_w(b)`.
* `TauCeti.ADLV.leviOrbitMap`: the map on orbits, for a family of elements `c`.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_eq_iUnion_smul_image_leviMap`: the locus is covered by
  the translates of the images.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_exists_levi`: the resulting criterion for
  nonemptiness.
* `TauCeti.ADLV.leviOrbitMap_surjective` and `TauCeti.ADLV.leviOrbitMap_injective`: the bijection on
  orbits.
* `TauCeti.ADLV.smul_leviHom_eq_leviHom_iff`: the translates which meet, for an injective comparison
  map.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, Theorem 2.1.4.
* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, Theorem 3.3.1.
* U. Görtz, X. He and S. Nie, *Erratum: P-alcoves and nonemptiness of affine Deligne–Lusztig
  varieties*, [author's version](https://www.esaga.uni-due.de/f/ulrich.goertz/pdf/Erratum-GHN.pdf),
  for the need to consider several classes of `L`.
-/

public section

open MonoidHom Subgroup MulAction

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

section LeviMap

variable (I L : Subgroup H) (x : H)

/-- The subgroup `L ∩ x⁻¹ I x` of `L`, defined as the stabilizer of the point `x⁻¹ I` of `H ⧸ I`. -/
def leviLevel : Subgroup L :=
  stabilizer L ((x⁻¹ : H) : H ⧸ I)

/-- The map `L ⧸ K → H ⧸ I`, `y K ↦ y x⁻¹ I`, for `K = L ∩ x⁻¹ I x`. -/
def leviMap : L ⧸ leviLevel I L x → H ⧸ I :=
  ofQuotientStabilizer L ((x⁻¹ : H) : H ⧸ I)

variable {I L x}

/-- An element `a` of `L` lies in `L ∩ x⁻¹ I x` exactly when `x * a * x⁻¹ ∈ I`. -/
@[simp]
theorem mem_leviLevel_iff {a : L} : a ∈ leviLevel I L x ↔ x * a * x⁻¹ ∈ I := by
  rw [leviLevel, mem_stabilizer_iff, Subgroup.smul_def, smul_quotientGroup_mk_eq_self_iff, inv_inv]

variable (I L) in
/-- For `x = 1` the level is the intersection of `I` with `L`. -/
@[simp]
theorem leviLevel_one : leviLevel I L 1 = I.subgroupOf L := by
  ext a
  simp [mem_leviLevel_iff, mem_subgroupOf]

/-- The map `leviMap` sends the coset of `y` to the coset of `y * x⁻¹`. -/
@[simp]
theorem leviMap_mk (y : L) : leviMap I L x y = ((y * x⁻¹ : H) : H ⧸ I) :=
  (rfl)

/-- The translate by `g` of the image of the coset of `y` is the coset of `g * (y * x⁻¹)`. -/
theorem smul_leviMap_mk (g : H) (y : L) :
    g • leviMap I L x y = ((g * (y * x⁻¹) : H) : H ⧸ I) := by
  rw [leviMap_mk, MulAction.Quotient.smul_coe, smul_eq_mul]

/-- The map `leviMap` is equivariant for the left translations by `L`. -/
theorem leviMap_smul (a : L) (q : L ⧸ leviLevel I L x) :
    leviMap I L x (a • q) = (a : H) • leviMap I L x q :=
  ofQuotientStabilizer_smul L _ a q

variable (I L x) in
/-- The map `leviMap` is injective. -/
theorem leviMap_injective : Function.Injective (leviMap I L x) :=
  injective_ofQuotientStabilizer L _

end LeviMap

variable {σ : H →* H} {I L : Subgroup H} {σL : L →* L} {w x b g g' : H} {w₀ c c' : L}

/-- Let `σ(I) = I` and `σ x = x`, and suppose that `L` contains every element `a` with `σ a ∈ L`.
Then the restriction `σL` of `σ` to `L` maps `L ∩ x⁻¹ I x` onto itself. -/
theorem map_leviLevel (hI : I.map σ = I)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hL : ∀ a, σ a ∈ L → a ∈ L) (hx : σ x = x) :
    (leviLevel I L x).map σL = leviLevel I L x := by
  have hσc (a : L) : (σL a : H) = σ a := DFunLike.congr_fun hσL a
  ext a
  rw [mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_leviLevel_iff] at ha ⊢
    simpa [hσc, hx] using hI.le (mem_map_of_mem σ ha)
  · intro ha
    rw [mem_leviLevel_iff, ← hI] at ha
    obtain ⟨i, hi, hia⟩ := ha
    have hai : σ (x⁻¹ * i * x) = a := by simp [hia, hx, mul_assoc]
    refine ⟨⟨x⁻¹ * i * x, hL _ (hai ▸ a.property)⟩, ?_, Subtype.ext ((hσc _).trans hai)⟩
    simpa [mem_leviLevel_iff, mul_assoc] using hi

/-- If `g * c * (σ g)⁻¹ = b` for an element `c` of `L`, then the twisted conjugate of `b` by
`g * (y * x⁻¹)`, for `y ∈ L`, is `x * z * (σ x)⁻¹` for the twisted conjugate `z` of `c` by `y`. -/
theorem twistedConjugate_mul_mul_inv (hσL : L.subtype.comp σL = σ.comp L.subtype)
    (hc : g * c * (σ g)⁻¹ = b) (y : L) :
    σ.twistedConjugate b (g * (y * x⁻¹)) = x * σL.twistedConjugate c y * (σ x)⁻¹ := by
  have hσy : (σL y : H) = σ y := DFunLike.congr_fun hσL y
  simp [← hc, hσy, mul_assoc]

/-- Let `w₀ = x⁻¹ * w * σ x` lie in `L`. Then `z ↦ x * z * (σ x)⁻¹` identifies the twisted cell of
`w₀` for the subgroup `K = L ∩ x⁻¹ I x` of `L` with the elements of `x L (σ x)⁻¹` in the twisted
cell of `w` for `x L x⁻¹ ∩ I`. -/
theorem mul_mul_inv_mem_twistedCell_iff (hσL : L.subtype.comp σL = σ.comp L.subtype)
    (hw₀ : x⁻¹ * w * σ x = w₀) {z : L} :
    x * z * (σ x)⁻¹ ∈ twistedCell σ (L.map (MulAut.conj x).toMonoidHom ⊓ I) w ↔
      z ∈ twistedCell σL (leviLevel I L x) w₀ := by
  have hσc (a : L) : (σL a : H) = σ a := DFunLike.congr_fun hσL a
  have hw : w = x * w₀ * (σ x)⁻¹ := by simp [← hw₀, mul_assoc]
  simp only [mem_twistedCell_iff]
  constructor
  · rintro ⟨_, ⟨⟨a, ha, rfl⟩, haI⟩, _, ⟨⟨d, hd, rfl⟩, hdI⟩, h⟩
    refine ⟨⟨a, ha⟩, mem_leviLevel_iff.mpr haI, ⟨d, hd⟩, mem_leviLevel_iff.mpr hdI,
      Subtype.ext <| mul_right_cancel (b := (σ x)⁻¹) ?_⟩
    simpa [hw, hσc, mul_assoc] using h
  · rintro ⟨a, ha, d, hd, rfl⟩
    exact ⟨_, ⟨mem_map_of_mem _ a.property, mem_leviLevel_iff.mp ha⟩,
      _, ⟨mem_map_of_mem _ d.property, mem_leviLevel_iff.mp hd⟩, by simp [hw, hσc, mul_assoc]⟩

/-- If `y K` is a point of the locus of `L` for `c` and `w₀`, and `g` conjugates `c` to `b`, then
the twisted conjugate of `b` by `g * (y * x⁻¹)` lies in the twisted cell of `w` for `x L x⁻¹ ∩ I`.
-/
private theorem twistedConjugate_mem_twistedCell
    (hK : leviLevel I L x ≤ (leviLevel I L x).map σL) (hσL : L.subtype.comp σL = σ.comp L.subtype)
    (hw₀ : x⁻¹ * w * σ x = w₀) (hc : g * c * (σ g)⁻¹ = b) {y : L}
    (hy : σL.twistedConjugate c y ∈
      DoubleCoset.doubleCoset w₀ (leviLevel I L x : Set L) (leviLevel I L x)) :
    σ.twistedConjugate b (g * (y * x⁻¹)) ∈
      twistedCell σ (L.map (MulAut.conj x).toMonoidHom ⊓ I) w := by
  rw [twistedConjugate_mul_mul_inv hσL hc]
  exact (mul_mul_inv_mem_twistedCell_iff hσL hw₀).mpr (doubleCoset_subset_twistedCell hK hy)

/-- **The image of a locus of `L`.** Let `K = L ∩ x⁻¹ I x`, and suppose that `σ(I) ≤ I` and
`K ≤ σL(K)`. If `g * c * (σ g)⁻¹ = b`, then the composite of `leviMap` with the translation by `g`
sends the locus of `L` for `c` and `w₀ = x⁻¹ * w * σ x` into the locus of `H` for `b` and `w`. -/
theorem smul_leviMap_mem_affineDeligneLusztigPoints (hI : I.map σ ≤ I)
    (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hc : g * c * (σ g)⁻¹ = b) {p : L ⧸ leviLevel I L x}
    (hp : p ∈ affineDeligneLusztigPoints σL (leviLevel I L x) c w₀) :
    g • leviMap I L x p ∈ affineDeligneLusztigPoints σ I b w := by
  obtain ⟨y, hy, rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hp
  refine mem_affineDeligneLusztigPoints_iff.mpr ⟨g * (y * x⁻¹), ?_, (smul_leviMap_mk g y).symm⟩
  exact twistedCell_subset_doubleCoset hI <| twistedCell_mono inf_le_right <|
    twistedConjugate_mem_twistedCell hK hσL hw₀ hc hy

/-- **The equivariant map `X^L_{w₀}(c) → X_w(b)`**, `p ↦ g • leviMap I L x p`, for an element `g`
with `g * c * (σ g)⁻¹ = b`. It is equivariant for the homomorphism `a ↦ g * a * g⁻¹` from the
`σ`-centralizer of `c` in `L` to the `σ`-centralizer of `b`. -/
def leviHom (hI : I.map σ ≤ I) (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hc : g * c * (σ g)⁻¹ = b) :
    affineDeligneLusztigSubMulAction σL (leviLevel I L x) c w₀
      →ₑ[twistedStabilizerMap (t := c) (b := b) (y := g) hσL (by simpa using hc)]
        affineDeligneLusztigSubMulAction σ I b w where
  toFun p := ⟨g • leviMap I L x p, (mem_affineDeligneLusztigSubMulAction_iff ..).mpr <|
    smul_leviMap_mem_affineDeligneLusztigPoints hI hK hσL hw₀ hc <|
      (mem_affineDeligneLusztigSubMulAction_iff ..).mp p.property⟩
  map_smul' a p := Subtype.ext <| by
    have h := leviMap_smul (I := I) (x := x) (a : L) (p : L ⧸ leviLevel I L x)
    simp only [SetLike.val_smul, Subgroup.smul_def] at h ⊢
    rw [h, coe_twistedStabilizerMap, smul_smul, smul_smul, inv_mul_cancel_right, subtype_apply]

/-- The underlying point of the image under `leviHom`. -/
@[simp]
theorem coe_leviHom (hI : I.map σ ≤ I) (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hc : g * c * (σ g)⁻¹ = b) (p : affineDeligneLusztigSubMulAction σL (leviLevel I L x) c w₀) :
    (leviHom hI hK hσL hw₀ hc p : H ⧸ I) = g • leviMap I L x p :=
  (rfl)

/-- The map `X^L_{w₀}(c) → X_w(b)` is injective. -/
theorem leviHom_injective (hI : I.map σ ≤ I) (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hc : g * c * (σ g)⁻¹ = b) : Function.Injective (leviHom hI hK hσL hw₀ hc) := fun p q hpq ↦ by
  have h := congrArg Subtype.val hpq
  rw [coe_leviHom, coe_leviHom, smul_left_cancel_iff] at h
  exact Subtype.ext (leviMap_injective I L x h)

/-- **Every point comes from `L`.** Let `K = L ∩ x⁻¹ I x`, and suppose that `I ≤ σ(I)` and
`σL(K) ≤ K`. If the comparison map for `J = x L x⁻¹ ∩ I` is surjective, then every point of `X_w(b)`
is of the form `g • leviMap I L x p` for an element `c` of `L`, an element `g` with
`g * c * (σ g)⁻¹ = b` and a point `p` of the locus of `L` for `c` and `w₀ = x⁻¹ * w * σ x`. -/
theorem exists_smul_leviMap_eq_of_mem (hI : I ≤ I.map σ)
    (hK : (leviLevel I L x).map σL ≤ leviLevel I L x)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hsurj : Function.Surjective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    {q : H ⧸ I} (hq : q ∈ affineDeligneLusztigPoints σ I b w) :
    ∃ (c : L) (g : H), g * c * (σ g)⁻¹ = b ∧
      ∃ p ∈ affineDeligneLusztigPoints σL (leviLevel I L x) c w₀, g • leviMap I L x p = q := by
  obtain ⟨g, hg, rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hq
  obtain ⟨i, hi, hm⟩ := TwistedProduct.toCell_surjective_iff.mp hsurj _
    (doubleCoset_subset_twistedCell hI hg)
  rw [twistedConjugate_twistedConjugate] at hm
  have hwL (a d : L) : ∃ c : L, (c : H) = x⁻¹ * (x * a * x⁻¹ * w * σ (x * d * x⁻¹)) * σ x :=
    have hσd : (σL d : H) = σ d := DFunLike.congr_fun hσL d
    ⟨a * w₀ * σL d, by simp [← hw₀, hσd, mul_assoc]⟩
  obtain ⟨c, hc⟩ : ∃ c : L, (c : H) = σ.twistedConjugate b (g * i * x) := by
    obtain ⟨_, ⟨⟨a, ha, rfl⟩, -⟩, _, ⟨⟨d, hd, rfl⟩, -⟩, h⟩ := mem_twistedCell_iff.mp hm
    obtain ⟨c, hc⟩ := hwL ⟨a, ha⟩ ⟨d, hd⟩
    refine ⟨c, hc.trans ?_⟩
    rw [twistedConjugate_mul, ← h]
    simp
  have hcb : g * i * x * c * (σ (g * i * x))⁻¹ = b := by simp [hc, mul_assoc]
  refine ⟨c, g * i * x, hcb, ((1 : L) : L ⧸ leviLevel I L x),
    mem_affineDeligneLusztigPoints_iff.mpr ⟨1, ?_, rfl⟩, ?_⟩
  · refine twistedCell_subset_doubleCoset hK ?_
    rw [twistedConjugate_apply, inv_one, one_mul, map_one, mul_one,
      ← mul_mul_inv_mem_twistedCell_iff hσL hw₀]
    convert hm using 1
    simp [hc, mul_assoc]
  · simpa [QuotientGroup.eq, mul_assoc] using hi

/-- An element `k` of `L` which conjugates the element of `L` defined by a point `y` for `c` to the
one defined by a point `y'` for `c'` gives the element `y' * k * y⁻¹`, which conjugates `c` to `c'`
and carries the first point to the second. -/
private theorem twistedConj_eq_and_smul_eq (hσL : L.subtype.comp σL = σ.comp L.subtype)
    (hc : g * c * (σ g)⁻¹ = b) (hc' : g' * c' * (σ g')⁻¹ = b) {k y y' : L}
    (hk : x * k * x⁻¹ ∈ I)
    (h : x * k * x⁻¹ * σ.twistedConjugate b (g * (y * x⁻¹)) * (σ (x * k * x⁻¹))⁻¹ =
      σ.twistedConjugate b (g' * (y' * x⁻¹))) :
    y' * k * y⁻¹ * c * (σL (y' * k * y⁻¹))⁻¹ = c' ∧
      (y' * k * y⁻¹) • (y : L ⧸ leviLevel I L x) = y' := by
  have hσk : (σL k : H) = σ k := DFunLike.congr_fun hσL k
  have hkL : k * σL.twistedConjugate c y * (σL k)⁻¹ = σL.twistedConjugate c' y' := by
    refine Subtype.ext (mul_left_cancel (a := x) (mul_right_cancel (b := (σ x)⁻¹) ?_))
    rw [twistedConjugate_mul_mul_inv hσL hc, twistedConjugate_mul_mul_inv hσL hc'] at h
    simpa [hσk, mul_assoc] using h
  constructor
  · calc y' * k * y⁻¹ * c * (σL (y' * k * y⁻¹))⁻¹
        = y' * (k * σL.twistedConjugate c y * (σL k)⁻¹) * (σL y')⁻¹ := by simp [mul_assoc]
      _ = c' := by
          rw [hkL]
          simp [mul_assoc]
  · rw [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel_right, QuotientGroup.eq,
      ← inv_mem_iff]
    simpa [mem_leviLevel_iff] using hk

/-- **Points of `L` with the same image.** Let `K = L ∩ x⁻¹ I x ≤ σL(K)`, and suppose that two
elements of the twisted cell of `w` for `x L x⁻¹ ∩ I` which are `σ`-conjugate under `I` are
`σ`-conjugate under `x L x⁻¹ ∩ I`. Let `p` and `p'` be points of the loci of `L` for `c` and `c'`,
and let `g` and `g'` conjugate `c` and `c'` to `b`. If `g • leviMap I L x p` and
`g' • leviMap I L x p'` are equal, then an element of `L` conjugates `c` to `c'` and carries `p` to
`p'`. -/
theorem exists_smul_eq_of_smul_leviMap_eq (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hfib : ∀ i ∈ I, ∀ m ∈ twistedCell σ (L.map (MulAut.conj x).toMonoidHom ⊓ I) w,
      ∀ m' ∈ twistedCell σ (L.map (MulAut.conj x).toMonoidHom ⊓ I) w, i * m * (σ i)⁻¹ = m' →
        ∃ a ∈ L.map (MulAut.conj x).toMonoidHom ⊓ I, a * m * (σ a)⁻¹ = m')
    (hc : g * c * (σ g)⁻¹ = b) (hc' : g' * c' * (σ g')⁻¹ = b) {p p' : L ⧸ leviLevel I L x}
    (hp : p ∈ affineDeligneLusztigPoints σL (leviLevel I L x) c w₀)
    (hp' : p' ∈ affineDeligneLusztigPoints σL (leviLevel I L x) c' w₀)
    (h : g • leviMap I L x p = g' • leviMap I L x p') :
    ∃ a : L, a * c * (σL a)⁻¹ = c' ∧ a • p = p' := by
  obtain ⟨y, hy, rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hp
  obtain ⟨y', hy', rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hp'
  have hm := twistedConjugate_mem_twistedCell hK hσL hw₀ hc hy
  have hm' := twistedConjugate_mem_twistedCell hK hσL hw₀ hc' hy'
  rw [smul_leviMap_mk, smul_leviMap_mk] at h
  obtain ⟨_, ⟨⟨k, hk, rfl⟩, hkI⟩, h⟩ := hfib ((g' * (y' * x⁻¹))⁻¹ * (g * (y * x⁻¹)))
    (QuotientGroup.eq.mp h.symm) _ hm _ hm' (by simp [mul_assoc])
  exact ⟨_, twistedConj_eq_and_smul_eq (k := ⟨k, hk⟩) hσL hc hc' hkI h⟩

/-- Let `K = L ∩ x⁻¹ I x ≤ σL(K)`, and suppose that the comparison map for `x L x⁻¹ ∩ I` is
injective. Let `p` and `p'` be points of the loci of `L` for `c` and `c'`, and let `g` and `g'`
conjugate `c` and `c'` to `b`. If `g • leviMap I L x p` and `g' • leviMap I L x p'` are equal, then
`g'⁻¹ * g` is an element of `L` which conjugates `c` to `c'` and carries `p` to `p'`. -/
theorem exists_smul_eq_of_smul_leviMap_eq_of_injective
    (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hinj : Function.Injective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    (hc : g * c * (σ g)⁻¹ = b) (hc' : g' * c' * (σ g')⁻¹ = b) {p p' : L ⧸ leviLevel I L x}
    (hp : p ∈ affineDeligneLusztigPoints σL (leviLevel I L x) c w₀)
    (hp' : p' ∈ affineDeligneLusztigPoints σL (leviLevel I L x) c' w₀)
    (h : g • leviMap I L x p = g' • leviMap I L x p') :
    ∃ a : L, g' * a = g ∧ a * c * (σL a)⁻¹ = c' ∧ a • p = p' := by
  obtain ⟨y, hy, rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hp
  obtain ⟨y', hy', rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hp'
  have hm := twistedConjugate_mem_twistedCell hK hσL hw₀ hc hy
  have hm' := twistedConjugate_mem_twistedCell hK hσL hw₀ hc' hy'
  rw [smul_leviMap_mk, smul_leviMap_mk] at h
  have hcell : TwistedProduct.toCell (TwistedProduct.mk inf_le_right
      ⟨(g' * (y' * x⁻¹))⁻¹ * (g * (y * x⁻¹)), QuotientGroup.eq.mp h.symm⟩ ⟨_, hm⟩) =
      TwistedProduct.toCell (TwistedProduct.mk inf_le_right 1 ⟨_, hm'⟩) :=
    TwistedProduct.toCell_mk_eq_toCell_mk_iff.mpr (by simp [mul_assoc])
  obtain ⟨_, ⟨⟨k, hk, rfl⟩, hkI⟩, hki, h⟩ := TwistedProduct.mk_eq_mk_iff.mp (hinj hcell)
  refine ⟨_, ?_, twistedConj_eq_and_smul_eq (k := ⟨k, hk⟩) hσL hc hc' hkI h.symm⟩
  have hk' : k = (y' : H)⁻¹ * g'⁻¹ * g * y :=
    mul_left_cancel (a := x) (mul_right_cancel (b := x⁻¹) (by simpa [mul_assoc] using hki))
  simp [hk', mul_assoc]

/-- **Nonemptiness by the loci of `L`.** Let `K = L ∩ x⁻¹ I x`, and suppose that `σ(I) = I` and
`σL(K) = K`. If the comparison map for `x L x⁻¹ ∩ I` is surjective, then `X_w(b)` is nonempty
exactly when some element `c` of `L` which is `σ`-conjugate to `b` in `H` has a nonempty locus for
`w₀ = x⁻¹ * w * σ x`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_exists_levi (hI : I.map σ = I)
    (hK : (leviLevel I L x).map σL = leviLevel I L x)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hsurj : Function.Surjective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _)) :
    (affineDeligneLusztigPoints σ I b w).Nonempty ↔
      ∃ c : L, TwistedConjClasses.mk σ c = TwistedConjClasses.mk σ b ∧
        (affineDeligneLusztigPoints σL (leviLevel I L x) c w₀).Nonempty := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨c, g, hc, p, hp, -⟩ := exists_smul_leviMap_eq_of_mem hI.ge hK.le hσL hw₀ hsurj hq
    exact ⟨c, (TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hc⟩).symm, p, hp⟩
  · rintro ⟨c, hc, p, hp⟩
    obtain ⟨g, hg⟩ := TwistedConjClasses.mk_eq_mk_iff.mp hc.symm
    exact ⟨_, smul_leviMap_mem_affineDeligneLusztigPoints hI.le hK.ge hσL hw₀ hg hp⟩

/-- **The translates of an image that meet.** If the comparison map for `x L x⁻¹ ∩ I` is injective,
then an element `j` of the `σ`-centralizer of `b` carries the image of `p` to the image of `p'`
exactly when `j = g * a * g⁻¹` for an element `a` of the `σ`-centralizer of `c` in `L` with
`a • p = p'`. -/
theorem smul_leviHom_eq_leviHom_iff (hI : I.map σ ≤ I)
    (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hinj : Function.Injective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    (hc : g * c * (σ g)⁻¹ = b) {j : @stabilizer H H _ σ.twistedConjAction b}
    {p p' : affineDeligneLusztigSubMulAction σL (leviLevel I L x) c w₀} :
    j • leviHom hI hK hσL hw₀ hc p = leviHom hI hK hσL hw₀ hc p' ↔
      ∃ a : @stabilizer L L _ σL.twistedConjAction c, g * a * g⁻¹ = (j : H) ∧ a • p = p' := by
  constructor
  · intro h
    have hjc := σ.mul_mul_inv_eq_of_mem_stabilizer_twistedConjAction j.property hc
    have h' := congrArg Subtype.val h
    rw [SetLike.val_smul, coe_leviHom, coe_leviHom, Subgroup.smul_def, smul_smul] at h'
    obtain ⟨a, hga, hac, hap⟩ := exists_smul_eq_of_smul_leviMap_eq_of_injective hK hσL hw₀ hinj hjc
      hc ((mem_affineDeligneLusztigSubMulAction_iff ..).mp p.property)
      ((mem_affineDeligneLusztigSubMulAction_iff ..).mp p'.property) h'
    exact ⟨⟨a, (mem_stabilizer_twistedConjAction_iff σL c a).mpr hac⟩, by simp [hga],
      Subtype.ext (by simpa only [SetLike.val_smul, Subgroup.smul_def] using hap)⟩
  · rintro ⟨a, ha, rfl⟩
    rw [map_smulₛₗ]
    congr 1
    exact Subtype.ext (by simp [ha])

section Orbits

variable {ι : Type*} {B : ι → L} {f : ι → H}

/-- Let `B i` be elements of `L` which are conjugated to `b` by `f i`. Suppose that the comparison
map for `x L x⁻¹ ∩ I` is surjective, and that every element of `L` which is `σ`-conjugate to `b` in
`H` and has a nonempty locus is `σ`-conjugate in `L` to one of the `B i`. Then every point of
`X_w(b)` is a translate, by an element of the `σ`-centralizer of `b`, of a point in the image for
one of the `B i`. -/
theorem exists_mem_stabilizer_smul_smul_leviMap_eq (hI : I ≤ I.map σ)
    (hK : (leviLevel I L x).map σL ≤ leviLevel I L x)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hB : ∀ i, f i * B i * (σ (f i))⁻¹ = b)
    (hsurj : Function.Surjective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    (hcov : ∀ c : L, TwistedConjClasses.mk σ c = .mk σ b →
      (affineDeligneLusztigPoints σL (leviLevel I L x) c w₀).Nonempty →
        ∃ i, TwistedConjClasses.mk σL (B i) = .mk σL c)
    {q : H ⧸ I} (hq : q ∈ affineDeligneLusztigPoints σ I b w) :
    ∃ i, ∃ j ∈ @stabilizer H H _ σ.twistedConjAction b,
      ∃ p ∈ affineDeligneLusztigPoints σL (leviLevel I L x) (B i) w₀,
        j • f i • leviMap I L x p = q := by
  obtain ⟨c, g, hc, p, hp, rfl⟩ := exists_smul_leviMap_eq_of_mem hI hK hσL hw₀ hsurj hq
  obtain ⟨i, hi⟩ := hcov c (TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g, hc⟩).symm ⟨p, hp⟩
  obtain ⟨a, ha⟩ := TwistedConjClasses.mk_eq_mk_iff.mp hi
  have hσa : (σL a : H) = σ a := DFunLike.congr_fun hσL a
  refine ⟨i, g * (a : H)⁻¹ * (f i)⁻¹, ?_, a • p, ?_, ?_⟩
  · have hBi : (B i : H) = a * c * (σ a)⁻¹ := by simp [← ha, hσa]
    rw [mem_stabilizer_twistedConjAction_iff]
    conv_lhs => rw [← hB i, hBi]
    conv_rhs => rw [← hc]
    simp [mul_assoc]
  · rw [← ha, smul_mem_affineDeligneLusztigPoints_twistedConj_iff]
    exact hp
  · rw [leviMap_smul, smul_smul, smul_smul]
    simp [mul_assoc]

/-- **The Levi images cover the locus.** Let `K = L ∩ x⁻¹ I x`, and suppose that `σ(I) = I` and
`σL(K) = K`, and that the comparison map for `x L x⁻¹ ∩ I` is surjective. Let `B i` be elements of
`L` which are conjugated to `b` by `f i`, such that every element of `L` which is `σ`-conjugate to
`b` in `H` and has a nonempty locus is `σ`-conjugate in `L` to one of the `B i`. Then `X_w(b)` is
the union, over `i` and the elements `j` of the `σ`-centralizer of `b`, of the translates by
`j * f i` of the images of the loci of `L` for the `B i`. -/
theorem affineDeligneLusztigPoints_eq_iUnion_smul_image_leviMap (hI : I.map σ = I)
    (hK : (leviLevel I L x).map σL = leviLevel I L x)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hB : ∀ i, f i * B i * (σ (f i))⁻¹ = b)
    (hsurj : Function.Surjective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    (hcov : ∀ c : L, TwistedConjClasses.mk σ c = .mk σ b →
      (affineDeligneLusztigPoints σL (leviLevel I L x) c w₀).Nonempty →
        ∃ i, TwistedConjClasses.mk σL (B i) = .mk σL c) :
    affineDeligneLusztigPoints σ I b w =
      ⋃ i, ⋃ j ∈ @stabilizer H H _ σ.twistedConjAction b, (fun p ↦ j • f i • leviMap I L x p) ''
        affineDeligneLusztigPoints σL (leviLevel I L x) (B i) w₀ := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  refine ⟨exists_mem_stabilizer_smul_smul_leviMap_eq hI.ge hK.le hσL hw₀ hB hsurj hcov, ?_⟩
  rintro ⟨i, j, hj, p, hp, rfl⟩
  exact (smul_mem_affineDeligneLusztigPoints_iff_of_mem_stabilizer hj w _).mpr
    (smul_leviMap_mem_affineDeligneLusztigPoints hI.le hK.ge hσL hw₀ (hB i) hp)

/-- **The map on orbits.** For elements `B i` of `L` which are conjugated to `b` by `f i`, this is
the map from the disjoint union of the orbit spaces of the `σ`-centralizers of the `B i` on the loci
of `L` to the orbit space of the `σ`-centralizer of `b` on `X_w(b)` which is induced by the maps
`leviHom`. -/
def leviOrbitMap (hI : I.map σ ≤ I) (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hB : ∀ i, f i * B i * (σ (f i))⁻¹ = b) :
    (Σ i, orbitRel.Quotient (@stabilizer L L _ σL.twistedConjAction (B i))
      (affineDeligneLusztigSubMulAction σL (leviLevel I L x) (B i) w₀)) →
    orbitRel.Quotient (@stabilizer H H _ σ.twistedConjAction b)
      (affineDeligneLusztigSubMulAction σ I b w) :=
  fun q ↦ (leviHom hI hK hσL hw₀ (hB q.1)).orbitRelQuotientMap q.2

/-- The map on orbits sends the orbit of `p` to the orbit of its image under `leviHom`. -/
@[simp]
theorem leviOrbitMap_mk (hI : I.map σ ≤ I) (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hB : ∀ i, f i * B i * (σ (f i))⁻¹ = b) (i : ι)
    (p : affineDeligneLusztigSubMulAction σL (leviLevel I L x) (B i) w₀) :
    leviOrbitMap hI hK hσL hw₀ hB ⟨i, Quotient.mk _ p⟩ =
      Quotient.mk _ (leviHom hI hK hσL hw₀ (hB i) p) :=
  MulActionHom.orbitRelQuotientMap_mk _ p

/-- **Every orbit comes from `L`.** Let `K = L ∩ x⁻¹ I x`, and suppose that `σ(I) = I` and
`σL(K) = K`, and that the comparison map for `x L x⁻¹ ∩ I` is surjective. If every element of `L`
which is `σ`-conjugate to `b` in `H` and has a nonempty locus is `σ`-conjugate in `L` to one of the
`B i`, then the map on orbits is surjective. -/
theorem leviOrbitMap_surjective (hI : I.map σ = I)
    (hK : (leviLevel I L x).map σL = leviLevel I L x)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hB : ∀ i, f i * B i * (σ (f i))⁻¹ = b)
    (hsurj : Function.Surjective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    (hcov : ∀ c : L, TwistedConjClasses.mk σ c = .mk σ b →
      (affineDeligneLusztigPoints σL (leviLevel I L x) c w₀).Nonempty →
        ∃ i, TwistedConjClasses.mk σL (B i) = .mk σL c) :
    Function.Surjective (leviOrbitMap hI.le hK.ge hσL hw₀ hB) := fun q ↦ by
  induction q using Quotient.inductionOn with | h q =>
  obtain ⟨i, j, hj, p, hp, h⟩ := exists_mem_stabilizer_smul_smul_leviMap_eq hI.ge hK.le hσL hw₀ hB
    hsurj hcov ((mem_affineDeligneLusztigSubMulAction_iff ..).mp q.property)
  refine ⟨⟨i, Quotient.mk _ ⟨p, (mem_affineDeligneLusztigSubMulAction_iff ..).mpr hp⟩⟩, ?_⟩
  rw [leviOrbitMap_mk, eq_comm]
  refine Quotient.sound (orbitRel_apply.mpr ⟨⟨j, hj⟩, Subtype.ext ?_⟩)
  simpa only [SetLike.val_smul, coe_leviHom, Subgroup.smul_def] using h

/-- **Different orbits of `L` have different images.** Suppose that two elements of the twisted cell
of `w` for `x L x⁻¹ ∩ I` which are `σ`-conjugate under `I` are `σ`-conjugate under `x L x⁻¹ ∩ I`. If
the `B i` lie in different `σ`-conjugacy classes of `L`, then the map on orbits is injective. -/
theorem leviOrbitMap_injective (hI : I.map σ ≤ I)
    (hK : leviLevel I L x ≤ (leviLevel I L x).map σL)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hB : ∀ i, f i * B i * (σ (f i))⁻¹ = b)
    (hfib : ∀ i ∈ I, ∀ m ∈ twistedCell σ (L.map (MulAut.conj x).toMonoidHom ⊓ I) w,
      ∀ m' ∈ twistedCell σ (L.map (MulAut.conj x).toMonoidHom ⊓ I) w, i * m * (σ i)⁻¹ = m' →
        ∃ a ∈ L.map (MulAut.conj x).toMonoidHom ⊓ I, a * m * (σ a)⁻¹ = m')
    (hinj : Function.Injective fun i ↦ TwistedConjClasses.mk σL (B i)) :
    Function.Injective (leviOrbitMap hI hK hσL hw₀ hB) := by
  rintro ⟨i, p⟩ ⟨i', p'⟩ h
  induction p using Quotient.inductionOn with | h p =>
  induction p' using Quotient.inductionOn with | h p' =>
  rw [leviOrbitMap_mk, leviOrbitMap_mk] at h
  obtain ⟨j, hj⟩ := orbitRel_apply.mp (Quotient.exact h)
  have hjB := σ.mul_mul_inv_eq_of_mem_stabilizer_twistedConjAction j.property (hB i')
  have hj' := congrArg Subtype.val hj
  simp only [SetLike.val_smul, coe_leviHom, Subgroup.smul_def, smul_smul] at hj'
  obtain ⟨a, ha, hap⟩ := exists_smul_eq_of_smul_leviMap_eq hK hσL hw₀ hfib hjB (hB i)
    ((mem_affineDeligneLusztigSubMulAction_iff ..).mp p'.property)
    ((mem_affineDeligneLusztigSubMulAction_iff ..).mp p.property) hj'
  obtain rfl : i = i' := hinj (TwistedConjClasses.mk_eq_mk_iff.mpr ⟨a, ha⟩)
  congr 1
  exact Quotient.sound (orbitRel_apply.mpr
    ⟨⟨a, (mem_stabilizer_twistedConjAction_iff σL (B i) a).mpr ha⟩,
      Subtype.ext (by simpa only [SetLike.val_smul, Subgroup.smul_def] using hap)⟩)

end Orbits

end TauCeti.ADLV
