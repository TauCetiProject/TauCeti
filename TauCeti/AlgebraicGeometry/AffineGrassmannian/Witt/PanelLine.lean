/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.AffineLine
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Affine lines in the Witt vector affine flag variety

Let `L` be the standard chain of lattices in `W(S)[1/p]ⁿ`, let `s` be the transposition of two
indices `a ≠ b`, and let `g ∈ GL_n(W(S)[1/p])`. For `c ∈ S`, the Teichmüller representative `[c]`
gives a chain `g (1 + [c] E_ab) s L`. This defines a natural map from the perfect affine line to the
Witt vector affine flag variety. If `a < b`, it is injective, so its image is an affine line. If
`a > b`, it is constant.

If `b` covers `a`, the points of this line over a perfect field are exactly the flags in relative
position `s` to `g L`: such flags are classified by an element of `W(K)` modulo `p`, which has a
unique Teichmüller representative. So the line is the panel of type `s` through `g L`, a projective
line, without `g L`.

## Main definitions

* `TauCeti.AffineGrassmannian.panelChain`: the chain `g (1 + [c] E_ab) s L`.
* `TauCeti.AffineGrassmannian.panelLine`: the map from the perfect affine line to the tuples of
  lattices given by these chains.

## Main results

* `TauCeti.AffineGrassmannian.awayNatCastBaseChange_panelChain`: compatibility with base change.
* `TauCeti.AffineGrassmannian.panelLine_app_mem_wittFlags`: the chains are points of the affine flag
  variety.
* `TauCeti.AffineGrassmannian.panelChain_injective` and
  `TauCeti.AffineGrassmannian.panelLine_app_injective`: for `a < b`, the chain determines `c`.
* `TauCeti.AffineGrassmannian.panelChain_eq_of_mul_eq_one`: for `a < b` and `c d = 1`, the chain of
  `c` is `g (1 + [d] E_ba) L`, so that `g L` is the point `d = 0` of a second chart.
* `TauCeti.AffineGrassmannian.hasChainPosition_swap_iff_exists_panelChain`: over a perfect ring
  and for `a ⋖ b`, the flags in relative position `s` to `g L` are the chains
  `g (1 + [c] E_ab) s L`.

## References

* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), 403–492.
-/

public section

open CategoryTheory Equiv IsLocalRing _root_.Matrix SemidirectProduct
open TauCeti.CommAlgCat TauCeti.CommAlgCat.PerfectFpAlgCat

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ} {a b : Fin n}

local notation "𝕎" => WittVector p

section Ring

variable {S T : Type*} [CommRing S] [CommRing T]
  [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))]
  [FaithfulSMul (WittVector p T) (Localization.Away (p : WittVector p T))]

/-- The chain `g (1 + [c] E_ab) s L` of lattices, where `L` is the standard chain, `s` is the
transposition of `a` and `b`, and `[c]` is the Teichmüller representative of `c`. -/
noncomputable def panelChain (hab : a ≠ b) (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) (c : S)
    (i : Fin n) : ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin n → Localization.Away (p : 𝕎 S)) :=
  (g * transvectionUnit hab (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
    permutationGL (swap a b)) • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) i

/-- Unfolds `TauCeti.AffineGrassmannian.panelChain`. -/
theorem panelChain_apply (hab : a ≠ b) (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) (c : S)
    (i : Fin n) : panelChain hab g c i =
      (g * transvectionUnit hab (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
        permutationGL (swap a b)) •
          standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) i :=
  (rfl)

/-- The base change of `panelChain hab g c` along `f : S → T` is the chain for the base change of
`g` and `f c`. -/
theorem awayNatCastBaseChange_panelChain (f : S →+* T) (hab : a ≠ b)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) (c : S) (i : Fin n) :
    (panelChain hab g c i).awayNatCastBaseChange (WittVector.map f) =
      panelChain hab
        (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map f)) g) (f c) i := by
  rw [panelChain_apply, panelChain_apply, awayNatCastBaseChange_GL_smul,
    awayNatCastBaseChange_standardChain _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T))]
  simp only [map_mul, map_transvectionUnit, map_permutationGL,
    Localization.awayNatCastMap_algebraMap, WittVector.map_teichmuller]

/-- The chain `panelChain hab g c` is a translate of the standard chain. -/
theorem isStandardChain_panelChain (hab : a ≠ b)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) (c : S) :
    IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) (panelChain hab g c) :=
  isStandardChain_iff.2 ⟨_, fun i ↦ (panelChain_apply hab g c i).symm⟩

/-- In characteristic `p`, the chain `panelChain hab g c` determines `c`, for indices `a < b`. -/
theorem panelChain_injective [CharP S p] (hab : a < b)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) : Function.Injective (panelChain hab.ne g) := by
  intro c d h
  have h := (smul_standardChain_swap_eq_iff hab).1
    (by simpa only [funext_iff, panelChain_apply] using h)
  -- The zeroth coefficient of a multiple of `p` vanishes.
  have h := map_dvd (WittVector.constantCoeff (p := p) (R := S)) h
  rw [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa [eq_comm] using h

/-- **The second chart of a panel.** If `c d = 1`, then the chain `g (1 + [c] E_ab) s L` of the
panel is `g (1 + [d] E_ba) L`. For `d = 0` the latter is `g L`, the point of the panel at infinity.
-/
theorem panelChain_eq_of_mul_eq_one (hab : a < b) (g : GL (Fin n) (Localization.Away (p : 𝕎 S)))
    {c d : S} (h : c * d = 1) (i : Fin n) : panelChain hab.ne g c i =
      (g * transvectionUnit hab.ne' (algebraMap (𝕎 S) _ (WittVector.teichmuller p d))) •
        standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) i := by
  have h : WittVector.teichmuller p c * WittVector.teichmuller p d = 1 := by
    rw [← map_mul, h, map_one]
  set x := WittVector.teichmuller p c
  set y := WittVector.teichmuller p d
  -- The two matrices differ by a matrix that is upper triangular.
  have hu : (transvectionUnit hab.ne' (algebraMap (𝕎 S) (Localization.Away (p : 𝕎 S)) y))⁻¹ *
      (transvectionUnit hab.ne (algebraMap (𝕎 S) _ x) * permutationGL (swap a b)) =
        GeneralLinearGroup.map (algebraMap (𝕎 S) _)
          (transvectionUnit hab.ne' (-y) * (transvectionUnit hab.ne x *
            permutationGL (swap a b))) := by
    simp only [map_mul, map_transvectionUnit, map_permutationGL, transvectionUnit_inv, map_neg]
  rw [panelChain_apply, mul_assoc, mul_smul, mul_smul g, smul_left_cancel_iff, ← inv_smul_eq_iff,
    ← mul_smul, hu]
  refine forall_map_smul_standardChain_eq_iff.2 (fun k l hkl ↦ ?_) i
  rw [← mul_assoc, coe_mul_permutationGL_apply, coe_mul_transvectionUnit_apply,
    coe_transvectionUnit_eq_one_add_single]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  obtain rfl | hla := eq_or_ne l a
  · obtain rfl | hkb := eq_or_ne b k
    · simp [hab.ne, hab.ne', mul_comm y, h]
    · simp [hkl.ne', hkb, hkb.symm]
  obtain rfl | hlb := eq_or_ne l b
  · simp [hab.ne, hkl.ne, (hab.trans hkl).ne']
  · simp [swap_apply_of_ne_of_ne hla hlb, hlb, hkl.ne', hla.symm]

/-- **The chains in relative position `s` to `g L`** over a perfect ring `S` of characteristic `p`,
for the transposition `s` of two adjacent indices `a ⋖ b`, are the chains `panelChain hab g c` for
`c ∈ S`. -/
theorem hasChainPosition_swap_iff_exists_panelChain [CharP S p] [PerfectRing S p] (hab : a ⋖ b)
    {g : GL (Fin n) (Localization.Away (p : 𝕎 S))}
    {Λ : Fin n → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin n → Localization.Away (p : 𝕎 S))} :
    HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) (inr (swap a b))
        (fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) i) Λ ↔
      ∃ c, panelChain hab.ne g c = Λ := by
  rw [hasChainPosition_swap_smul_standardChain_iff hab]
  simp only [funext_iff, panelChain_apply]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.coeff 0, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨WittVector.teichmuller p c, fun i ↦ (hc i).symm⟩⟩
  -- The chain only depends on `c` modulo `p`.
  refine fun i ↦ .trans (congrFun ((smul_standardChain_swap_eq_iff hab.lt).2 ?_) i) (hc i).symm
  rw [← WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius S p),
    WittVector.sub_coeff_zero]
  simp

end Ring

/-- The natural map `t ↦ g (1 + [t] E_ab) s L` from the affine line to the affine flag variety, for
`g ∈ GL_n(W(k)[1/p])` and the transposition `s` of `a` and `b`. If `b` covers `a`, it parametrises,
over perfect fields, the chains in relative position `s` to `g L`. If `a > b`, it is constant. -/
noncomputable def panelLine (hab : a ≠ b) (g : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    affineSpace.{w} p k Unit ⟶
      FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k where
  app S := ↾fun t ↦ panelChain hab (wittMapGL S.obj g) (t ())
  naturality S T f := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ funext fun i ↦ ?_
    -- By definition, `f` acts on the coordinate `t ()` and by base change on lattices.
    exact ((awayNatCastBaseChange_panelChain (f.hom.hom : S.obj →+* T.obj) hab _ _ i).trans (by
      rw [map_wittMapGL]; rfl)).symm

/-- The value of `TauCeti.AffineGrassmannian.panelLine` at a point `t`. -/
@[simp↓]
theorem panelLine_app_apply (hab : a ≠ b) (g : GL (Fin n) (Localization.Away (p : 𝕎 k)))
    {S : PerfectFpAlgCat.{w} p k} (t : Unit → S.obj) :
    (panelLine hab g).app S t = panelChain hab (wittMapGL S.obj g) (t ()) :=
  (rfl)

/-- For `a < b`, the map `TauCeti.AffineGrassmannian.panelLine` is injective. -/
theorem panelLine_app_injective (hab : a < b) (g : GL (Fin n) (Localization.Away (p : 𝕎 k)))
    (S : PerfectFpAlgCat.{w} p k) : Function.Injective ((panelLine hab.ne g).app S) := by
  intro t t' h
  refine funext fun _ ↦ ?_
  cases subsingleton_or_nontrivial S.obj
  · exact Subsingleton.elim (α := S.obj) _ _
  have := S.property.charP_of_nontrivial
  exact panelChain_injective (S := S.obj) hab _
    ((panelLine_app_apply hab.ne g t).symm.trans (h.trans (panelLine_app_apply hab.ne g t')))

/-- The map `TauCeti.AffineGrassmannian.panelLine` takes values in the affine flag variety. -/
theorem panelLine_app_mem_wittFlags (hab : a ≠ b) (g : GL (Fin n) (Localization.Away (p : 𝕎 k)))
    {S : PerfectFpAlgCat.{w} p k} (t : Unit → S.obj) :
    (panelLine hab g).app S t ∈ (wittFlags p k n).obj S := by
  refine mem_wittFlags.2 fun K _ _ _ φ ↦ ?_
  simp only [panelLine_app_apply, awayNatCastBaseChange_panelChain]
  exact isStandardChain_panelChain hab _ _

end TauCeti.AffineGrassmannian
