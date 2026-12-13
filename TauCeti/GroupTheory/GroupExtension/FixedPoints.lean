/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# Fixed points of a group extension under compatible endomorphisms

Let `1 → N → E → G → 1` be a group extension `S`, and let `FN`, `FE`, `FG` be endomorphisms of
the three groups that commute with the inclusion `S.inl` and the projection `S.rightHom`. Taking
fixed points is left exact: the sequence

```text
1 → N^FN → E^FE → G^FG
```

is exact, which is `GroupExtension.range_fixedSubgroupMap_inl`. The last map need not be
surjective: for a lift `e` of a fixed point of `G`, the element `e⁻¹ * FE e` of the kernel
measures the failure of `e` to be fixed. When every fixed point of `G` does lift to a fixed point
of `E`, the fixed points form an extension `GroupExtension.fixedPoints` of `G^FG` by `N^FN`.

This is the case when the extension has a splitting `s` compatible with the endomorphisms
(`GroupExtension.fixedSubgroupMap_rightHom_surjective_of_splitting`). Then `s` restricts to a
splitting `GroupExtension.Splitting.fixedPoints` of the extension of fixed points, so Mathlib's
`GroupExtension.Splitting.semidirectProductMulEquiv` identifies `E^FE` with the semidirect product
`N^FN ⋊ G^FG`. The coordinates are those of `E`: a product `S.inl n * s g` is fixed exactly when
`n` and `g` are, `GroupExtension.Splitting.inl_mul_mem_fixedSubgroup_iff`.

## Main definitions and results

* `GroupExtension.range_fixedSubgroupMap_inl`: left exactness of fixed points.
* `GroupExtension.fixedPoints`: the extension of fixed subgroups, given surjectivity on fixed
  points.
* `GroupExtension.Splitting.rightHom_comp_eq_comp_rightHom`: an endomorphism compatible with the
  inclusion and a splitting is compatible with the projection.
* `GroupExtension.Splitting.inl_mul_mem_fixedSubgroup_iff`: fixedness is tested on coordinates.
* `GroupExtension.Splitting.fixedPoints`: the restricted splitting.
* `GroupExtension.Splitting.coe_fixedPoints_conjAct_apply`: the conjugation action of the
  restricted splitting is the restriction of the original one.
-/

public section

namespace GroupExtension

open TauCeti

variable {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)
  {FN : N →* N} {FE : E →* E} {FG : G →* G}

/-- **Left exactness of fixed points.** For endomorphisms compatible with a group extension, the
fixed points of the kernel are the kernel of the projection on fixed points. -/
theorem range_fixedSubgroupMap_inl (hinl : S.inl.comp FN = FE.comp S.inl)
    (hright : S.rightHom.comp FE = FG.comp S.rightHom) :
    (S.inl.fixedSubgroupMap hinl).range = (S.rightHom.fixedSubgroupMap hright).ker := by
  rw [S.inl.range_fixedSubgroupMap_of_injective hinl S.inl_injective,
    MonoidHom.ker_fixedSubgroupMap, S.range_inl_eq_ker_rightHom]

/-- A splitting compatible with the endomorphisms lifts fixed points of the quotient to fixed
points of the extension. -/
theorem fixedSubgroupMap_rightHom_surjective_of_splitting
    (hright : S.rightHom.comp FE = FG.comp S.rightHom) (s : S.Splitting)
    (hs : s.toMonoidHom.comp FG = FE.comp s.toMonoidHom) :
    Function.Surjective (S.rightHom.fixedSubgroupMap hright) :=
  fun g ↦ ⟨s.toMonoidHom.fixedSubgroupMap hs g, Subtype.ext <| by
    rw [MonoidHom.coe_fixedSubgroupMap_apply, MonoidHom.coe_fixedSubgroupMap_apply,
      s.toMonoidHom_apply, s.rightHom_splitting]⟩

/-- The extension of fixed subgroups `1 → N^FN → E^FE → G^FG → 1` cut out by endomorphisms
compatible with a group extension, when every fixed point of the quotient lifts to a fixed
point. -/
def fixedPoints (hinl : S.inl.comp FN = FE.comp S.inl)
    (hright : S.rightHom.comp FE = FG.comp S.rightHom)
    (hsurj : Function.Surjective (S.rightHom.fixedSubgroupMap hright)) :
    GroupExtension ↥(fixedSubgroup FN) ↥(fixedSubgroup FE) ↥(fixedSubgroup FG) where
  inl := S.inl.fixedSubgroupMap hinl
  rightHom := S.rightHom.fixedSubgroupMap hright
  inl_injective := S.inl.fixedSubgroupMap_injective hinl S.inl_injective
  range_inl_eq_ker_rightHom := S.range_fixedSubgroupMap_inl hinl hright
  rightHom_surjective := hsurj

@[simp]
theorem fixedPoints_inl (hinl : S.inl.comp FN = FE.comp S.inl)
    (hright : S.rightHom.comp FE = FG.comp S.rightHom)
    (hsurj : Function.Surjective (S.rightHom.fixedSubgroupMap hright)) :
    (S.fixedPoints hinl hright hsurj).inl = S.inl.fixedSubgroupMap hinl :=
  (rfl)

@[simp]
theorem fixedPoints_rightHom (hinl : S.inl.comp FN = FE.comp S.inl)
    (hright : S.rightHom.comp FE = FG.comp S.rightHom)
    (hsurj : Function.Surjective (S.rightHom.fixedSubgroupMap hright)) :
    (S.fixedPoints hinl hright hsurj).rightHom = S.rightHom.fixedSubgroupMap hright :=
  (rfl)

/-- The conjugation action of the fixed points of an extension on the fixed points of its kernel
is the restriction of the conjugation action of the extension. -/
@[simp]
theorem coe_fixedPoints_conjAct_apply (hinl : S.inl.comp FN = FE.comp S.inl)
    (hright : S.rightHom.comp FE = FG.comp S.rightHom)
    (hsurj : Function.Surjective (S.rightHom.fixedSubgroupMap hright))
    (e : ↥(fixedSubgroup FE)) (n : ↥(fixedSubgroup FN)) :
    ((S.fixedPoints hinl hright hsurj).conjAct e n : N) = S.conjAct (e : E) (n : N) := by
  apply S.inl_injective
  rw [S.inl_conjAct_comm, ← MonoidHom.coe_fixedSubgroupMap_apply S.inl hinl,
    ← MonoidHom.coe_fixedSubgroupMap_apply S.inl hinl, ← S.fixedPoints_inl hinl hright hsurj,
    (S.fixedPoints hinl hright hsurj).inl_conjAct_comm, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv]

namespace Splitting

variable {S}

/-- An endomorphism of an extension that is compatible with the inclusion of the kernel and with
a splitting is compatible with the projection to the quotient. -/
theorem rightHom_comp_eq_comp_rightHom (s : S.Splitting) (hinl : S.inl.comp FN = FE.comp S.inl)
    (hs : s.toMonoidHom.comp FG = FE.comp s.toMonoidHom) :
    S.rightHom.comp FE = FG.comp S.rightHom := by
  ext e
  obtain ⟨n, hn⟩ : e * (s (S.rightHom e))⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, s.rightHom_splitting,
      mul_inv_cancel]
  have he : FE e = S.inl (FN n) * s (FG (S.rightHom e)) := by
    have h₁ : FE (S.inl n) = S.inl (FN n) := (DFunLike.congr_fun hinl n).symm
    have h₂ : FE (s (S.rightHom e)) = s (FG (S.rightHom e)) :=
      (DFunLike.congr_fun hs (S.rightHom e)).symm
    rw [← h₁, ← h₂, ← map_mul, hn, inv_mul_cancel_right]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he, map_mul, S.rightHom_inl, one_mul,
    s.rightHom_splitting]

/-- **Fixedness is tested on coordinates.** For an endomorphism compatible with the inclusion of
the kernel and with a splitting `s`, the product `S.inl n * s g` is fixed exactly when `n` and
`g` are fixed. -/
theorem inl_mul_mem_fixedSubgroup_iff (s : S.Splitting) (hinl : S.inl.comp FN = FE.comp S.inl)
    (hs : s.toMonoidHom.comp FG = FE.comp s.toMonoidHom) {n : N} {g : G} :
    S.inl n * s g ∈ fixedSubgroup FE ↔ n ∈ fixedSubgroup FN ∧ g ∈ fixedSubgroup FG := by
  have h₁ : FE (S.inl n) = S.inl (FN n) := (DFunLike.congr_fun hinl n).symm
  have h₂ : FE (s g) = s (FG g) := (DFunLike.congr_fun hs g).symm
  simp only [mem_fixedSubgroup, map_mul, h₁, h₂]
  refine ⟨fun h ↦ ?_, fun ⟨hn, hg⟩ ↦ by rw [hn, hg]⟩
  have hg : FG g = g := by
    simpa only [map_mul, S.rightHom_inl, one_mul, s.rightHom_splitting] using
      congrArg S.rightHom h
  rw [hg] at h
  exact ⟨S.inl_injective (mul_right_cancel h), hg⟩

/-- The restriction of a splitting compatible with the endomorphisms to a splitting of the
extension of fixed subgroups. -/
def fixedPoints (s : S.Splitting) (hinl : S.inl.comp FN = FE.comp S.inl)
    (hs : s.toMonoidHom.comp FG = FE.comp s.toMonoidHom) :
    (S.fixedPoints hinl (s.rightHom_comp_eq_comp_rightHom hinl hs)
      (S.fixedSubgroupMap_rightHom_surjective_of_splitting _ s hs)).Splitting where
  toMonoidHom := s.toMonoidHom.fixedSubgroupMap hs
  rightInverse_rightHom g := Subtype.ext <| by
    rw [GroupExtension.fixedPoints_rightHom, MonoidHom.toFun_eq_coe,
      MonoidHom.coe_fixedSubgroupMap_apply, MonoidHom.coe_fixedSubgroupMap_apply,
      s.toMonoidHom_apply, s.rightHom_splitting]

@[simp]
theorem coe_fixedPoints_apply (s : S.Splitting) (hinl : S.inl.comp FN = FE.comp S.inl)
    (hs : s.toMonoidHom.comp FG = FE.comp s.toMonoidHom) (g : ↥(fixedSubgroup FG)) :
    (s.fixedPoints hinl hs g : E) = s (g : G) :=
  MonoidHom.coe_fixedSubgroupMap_apply s.toMonoidHom hs g

/-- The action of the fixed points of the quotient on the fixed points of the kernel through the
restricted splitting is the restriction of the action through the original splitting. -/
theorem coe_fixedPoints_conjAct_apply (s : S.Splitting) (hinl : S.inl.comp FN = FE.comp S.inl)
    (hs : s.toMonoidHom.comp FG = FE.comp s.toMonoidHom) (g : ↥(fixedSubgroup FG))
    (n : ↥(fixedSubgroup FN)) :
    ((s.fixedPoints hinl hs).conjAct g n : N) = s.conjAct (g : G) (n : N) := by
  rw [conjAct_apply, conjAct_apply, GroupExtension.coe_fixedPoints_conjAct_apply,
    coe_fixedPoints_apply]

end Splitting

end GroupExtension
