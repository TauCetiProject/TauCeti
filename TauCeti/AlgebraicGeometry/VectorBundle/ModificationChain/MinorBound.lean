/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.OpenHom
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.PoleBound
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.FittingIdeal
import TauCeti.Order.Fin.Induction

/-!
# Chains of modifications with bounded minors

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles of rank `n` on a scheme `X`,
in which `φ_j : E_j ⤳ E_{j + 1}` is an isomorphism over an open `U_j`. This file bounds the poles
and zeros of all exterior powers `⋀ʳ φ_j`, that is, of the minors of `φ_j`. The bounds are pairs of
ideal sheaves `I_{r, j}` and `J_{r, j}`: if these are the ideal sheaves of effective Cartier
divisors `D` and `D'`, then `⋀ʳ φ_j` is required to come from a morphism
`⋀ʳ E_j ⟶ (⋀ʳ E_{j + 1})(D - D')`. For `r = n` the inverse of `⋀ⁿ φ_j` is required to satisfy the
opposite bound, so that `⋀ⁿ φ_j` is an isomorphism `⋀ⁿ E_j ≅ (⋀ⁿ E_{j + 1})(D - D')`.

Consider two lattices over a discrete valuation ring with uniformizer `t`, and let `s_r` be the sum
of the first `r` entries of a dominant coweight of `GL_n`. For the ideals `I_r = (t ^ a_r)` and
`J_r = (t ^ b_r)`, where `a_r, b_r ≥ 0` and `a_r - b_r = s_r`, these conditions say that the relative
position of the lattices is at most this coweight in the dominance order. For instance, `a_r` and
`b_r` can be the positive and the negative part of `s_r`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded`: the chains with bounded minors;
* `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded.hasPolesBoundedByDiv_modification`:
  the bound for `r = 1` is a bound on the modifications themselves;
* `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded_iff_of_mul_eq`: for effective Cartier
  divisors, the condition only depends on their differences;
* `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded.restrict`,
  `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded.pullback`: restriction to smaller
  opens and pullback along a morphism of schemes;
* `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded.composite`,
  `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded.coarsen`: bounds multiply when
  modifications are composed;
* `TauCeti.AlgebraicGeometry.ModificationChain.isMinorBounded_top_iff`: if restriction to the `U_j`
  is faithful, the bounds by the unit ideals say that the modifications are restrictions of
  isomorphisms;
* `TauCeti.AlgebraicGeometry.ModificationChain.exists_forall_isMinorBounded_pullback_iff`: bounds on
  the minors are closed conditions on the base of a family, if they hold after multiplication with
  ideal sheaves for which the products are ideals of finite relative effective Cartier divisors.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
* Y. Varshavsky, *Moduli spaces of principal F-bundles*, Selecta Math. 10 (2004), Section 2.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Modules Scheme.Modules.Hom
open Scheme.Opens (ι)

universe u

variable {X Y : Scheme.{u}} {n k : ℕ} {U V : Fin k → X.Opens}

/-- The first exterior power of a morphism `φ : E|_U ⟶ F|_U` of vector bundles has the same bounds as
`φ`. -/
@[simp]
theorem FiniteLocallyFreeSheaf.hasPolesBoundedByDiv_exteriorPowerOpenHom_one_iff {U : X.Opens}
    {E F : FiniteLocallyFreeSheaf X} {φ : (FiniteLocallyFreeSheaf.pullback (ι U)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (ι U)).obj F} {I J : X.IdealSheafData} :
    (toModuleHom (exteriorPowerOpenHom 1 φ)).HasPolesBoundedByDiv I J ↔
      (toModuleHom φ).HasPolesBoundedByDiv I J :=
  hasPolesBoundedByDiv_toModuleHom_iff_of_iso ((exteriorPowerOneIso X).app E)
    ((exteriorPowerOneIso X).app F) (exteriorPowerOpenHom_one_comp φ)

namespace ModificationChain

variable {I J I' J' : ℕ → Fin k → X.IdealSheafData}

/-- The property of a chain of modifications of bundles of rank `n` that, for every `j`, the
exterior powers `⋀ʳ` of the modification `E_j ⤳ E_{j + 1}` have poles bounded by `I r j` divided by
`J r j` for all `r`, and the `n`-th exterior power of its inverse has poles bounded by `J n j`
divided by `I n j`. -/
def isMinorBounded (I J : ℕ → Fin k → X.IdealSheafData) :
    ObjectProperty (ModificationChain n U) :=
  fun C ↦ ∀ j,
    (∀ r, (toModuleHom (exteriorPowerOpenHom r (C.modification j).hom)).HasPolesBoundedByDiv
      (I r j) (J r j)) ∧
    (toModuleHom (exteriorPowerOpenHom n (C.modification j).inv)).HasPolesBoundedByDiv
      (J n j) (I n j)

/-- The defining property of `isMinorBounded`. -/
theorem isMinorBounded_iff {C : ModificationChain n U} : isMinorBounded I J C ↔ ∀ j,
    (∀ r, (toModuleHom (exteriorPowerOpenHom r (C.modification j).hom)).HasPolesBoundedByDiv
      (I r j) (J r j)) ∧
    (toModuleHom (exteriorPowerOpenHom n (C.modification j).inv)).HasPolesBoundedByDiv
      (J n j) (I n j) := Iff.rfl

/-- **Bounds on the minors bound the modifications**: if a chain satisfies the bounds given by `I` and
`J`, the poles of its `j`-th modification are bounded by `I 1 j` divided by `J 1 j`. -/
theorem isMinorBounded.hasPolesBoundedByDiv_modification {C : ModificationChain n U}
    (hC : isMinorBounded I J C) (j : Fin k) :
    (toModuleHom (C.modification j).hom).HasPolesBoundedByDiv (I 1 j) (J 1 j) :=
  hasPolesBoundedByDiv_exteriorPowerOpenHom_one_iff.mp ((hC j).1 1)

/-- Bounds on the minors of a chain only depend on its isomorphism class. -/
instance : (isMinorBounded (n := n) (U := U) I J).IsClosedUnderIsomorphisms where
  of_iso {C D} e hC j := by
    let i (j : Fin (k + 1)) : (C.bundle j).obj ≅ (D.bundle j).obj :=
      (bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n).mapIso e
    have sq : CommSq (C.modification j).hom ((FiniteLocallyFreeSheaf.pullback (ι (U j))).map
        (i j.castSucc).hom) ((FiniteLocallyFreeSheaf.pullback (ι (U j))).map (i j.succ).hom)
        (D.modification j).hom := ⟨((modificationIso n U j).hom.naturality e.hom).symm⟩
    exact ⟨fun r ↦ (hasPolesBoundedByDiv_toModuleHom_iff_of_iso
        ((exteriorPower X r).mapIso (i j.castSucc)) ((exteriorPower X r).mapIso (i j.succ))
        (sq.exteriorPowerOpenHom r).w).mp ((hC j).1 r),
      (hasPolesBoundedByDiv_toModuleHom_iff_of_iso ((exteriorPower X n).mapIso (i j.succ))
        ((exteriorPower X n).mapIso (i j.castSucc))
        (sq.horiz_inv.exteriorPowerOpenHom n).w).mp (hC j).2⟩

/-- Bounds on the minors are weaker for smaller ideals `I` and larger ideals `J`, if these agree
in degree `n`. -/
theorem isMinorBounded_mono (hI : I' ≤ I) (hJ : J ≤ J') (hIn : I' n = I n) (hJn : J' n = J n) :
    isMinorBounded (n := n) (U := U) I J ≤ isMinorBounded I' J' :=
  fun _ hC j ↦ ⟨fun r ↦ ((hC j).1 r).mono (hI r j) (hJ r j), by
    rw [hIn, hJn]
    exact (hC j).2⟩

/-- **Bounds on the minors only depend on the differences of the divisors**: if all `J r j` and
`J' r j` are ideal sheaves of effective Cartier divisors and `I * J' = I' * J`, then a chain
satisfies the bounds given by `I` and `J` if and only if it satisfies those given by `I'` and
`J'`. -/
theorem isMinorBounded_iff_of_mul_eq
    (hJ : ∀ r j, (J r j).IsEffectiveCartier) (hJ' : ∀ r j, (J' r j).IsEffectiveCartier)
    (h : ∀ r j, I r j * J' r j = I' r j * J r j) {C : ModificationChain n U} :
    isMinorBounded I J C ↔ isMinorBounded I' J' C :=
  forall_congr' fun j ↦ and_congr
    (forall_congr' fun r ↦ hasPolesBoundedByDiv_iff_of_mul_eq (hJ' r j) (hJ r j) (h r j)
      (mul_comm _ _))
    (hasPolesBoundedByDiv_iff_of_mul_eq (hJ' n j) (hJ n j) (mul_comm _ _) (h n j))

/-- A chain whose modifications are restrictions of isomorphisms of bundles on `X` satisfies the
bounds given by `I` and `J` if `I ≤ J`, with equality in degree `n`. -/
theorem isMinorBounded_of_modification_eq_mapIso (h : I ≤ J) (hn : I n = J n)
    {C : ModificationChain n U} (φ : ∀ j : Fin k, (C.bundle j.castSucc).obj ≅ (C.bundle j.succ).obj)
    (hφ : ∀ j, C.modification j = (FiniteLocallyFreeSheaf.pullback (ι (U j))).mapIso (φ j)) :
    isMinorBounded I J C := fun j ↦ by
  simp only [hφ, Functor.mapIso_hom, Functor.mapIso_inv, exteriorPowerOpenHom_map]
  exact ⟨fun r ↦ hasPolesBoundedByDiv_toModuleHom_map (h r j) _,
    hasPolesBoundedByDiv_toModuleHom_map (congrFun hn j).ge _⟩

/-- The constant chain satisfies the bounds given by `I` and `J` if `I ≤ J`, with equality in degree
`n`. -/
theorem isMinorBounded_const (h : I ≤ J) (hn : I n = J n) (E : FixedRank X n) :
    isMinorBounded I J ((const n U).obj E) :=
  isMinorBounded_of_modification_eq_mapIso h hn (fun _ ↦ Iso.refl E.obj) fun _ ↦
    (Functor.mapIso_refl _ _).symm

/-- The trivial chain satisfies the bounds given by `I` and `J` if `I ≤ J`, with equality in degree
`n`. -/
theorem isMinorBounded_trivial (h : I ≤ J) (hn : I n = J n) : isMinorBounded I J (trivial n U) :=
  -- The trivial chain is the constant chain of `𝒪_X^n`, by definition.
  isMinorBounded_const h hn (FixedRank.free X n)

/-- **Chains without poles and zeros of minors.** If restriction to each of the opens `U_j` is
faithful, a chain satisfies the bounds on the minors given by the unit ideals if and only if its
modifications are restrictions of isomorphisms of bundles on `X`. -/
theorem isMinorBounded_top_iff (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).Faithful)
    {C : ModificationChain n U} : isMinorBounded ⊤ ⊤ C ↔
      ∀ j, ∃ φ : (C.bundle j.castSucc).obj ≅ (C.bundle j.succ).obj,
        (FiniteLocallyFreeSheaf.pullback (ι (U j))).mapIso φ = C.modification j := by
  constructor
  · intro h j
    -- By the bound for `r = 1`, the modification extends to a morphism `g` of bundles on `X`.
    obtain ⟨g, hg⟩ := hasPolesBoundedBy_top_toModuleHom_iff.mp
      (h.hasPolesBoundedByDiv_modification j).hasPolesBoundedBy
    obtain ⟨d, hd⟩ := hasPolesBoundedBy_top_toModuleHom_iff.mp
      (h j).2.hasPolesBoundedBy
    -- Its determinant is invertible with inverse `d`, hence `g` is invertible.
    have : IsIso ((exteriorPower X n).map g) := by
      refine ⟨d, (FiniteLocallyFreeSheaf.pullback (ι (U j))).map_injective ?_,
        (FiniteLocallyFreeSheaf.pullback (ι (U j))).map_injective ?_⟩ <;>
      · rw [Functor.map_comp, hd, ← exteriorPowerOpenHom_map, hg, ← exteriorPowerOpenHom_comp]
        simp
    have : IsIso g := (isIso_exteriorPower_map_top_iff g (C.bundle _).rank_apply
      (C.bundle _).rank_apply).mp this
    exact ⟨asIso g, Iso.ext hg⟩
  · intro h
    choose φ hφ using h
    exact isMinorBounded_of_modification_eq_mapIso le_rfl rfl φ fun j ↦ (hφ j).symm

/-- Restricting the modifications to smaller opens keeps the bounds on the minors. -/
theorem isMinorBounded.restrict {C : ModificationChain n U} (hC : isMinorBounded I J C)
    (h : ∀ j, V j ≤ U j) : isMinorBounded I J ((restrict h).obj C) := fun j ↦ by
  have h₁ r := ((hC j).1 r).restrictOpenHom (h j)
  have h₂ := (hC j).2.restrictOpenHom (h j)
  simp only [restrictOpenHom_exteriorPowerOpenHom] at h₁ h₂
  rw [restrict_obj_modification_hom, restrict_obj_modification_inv]
  exact ⟨h₁, h₂⟩

/-- Replacing the opens `U_j` by equal ones does not change the bounds on the minors. -/
theorem isMinorBounded_restrict_iff_of_eq {C : ModificationChain n U} (h : ∀ j, V j = U j) :
    isMinorBounded I J ((restrict fun j ↦ (h j).le).obj C) ↔ isMinorBounded I J C := by
  obtain rfl : V = U := funext h
  exact (isMinorBounded I J).prop_iff_of_iso (restrictRefl.app C)

/-- The bounds on the exterior powers of the pullback of a morphism `φ` on opens are those on the
pullbacks of the exterior powers of `φ`. -/
private theorem hasPolesBoundedByDiv_exteriorPowerOpenHom_pullbackOpenHom_iff {U : X.Opens}
    {W : Y.Opens} (g : Y ⟶ X) (h : W ≤ g ⁻¹ᵁ U) {E F : FiniteLocallyFreeSheaf X}
    (φ : (FiniteLocallyFreeSheaf.pullback (ι U)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (ι U)).obj F) (r : ℕ) {I J : Y.IdealSheafData} :
    (toModuleHom (exteriorPowerOpenHom r (g.pullbackOpenHom h φ))).HasPolesBoundedByDiv I J ↔
      (toModuleHom (g.pullbackOpenHom h (exteriorPowerOpenHom r φ))).HasPolesBoundedByDiv I J :=
  (hasPolesBoundedByDiv_toModuleHom_iff_of_iso
    ((FiniteLocallyFreeSheaf.pullbackExteriorPowerIso g r).app E)
    ((FiniteLocallyFreeSheaf.pullbackExteriorPowerIso g r).app F)
    (pullbackOpenHom_exteriorPowerOpenHom g h r φ)).symm

/-- Pullback of chains along `g : Y ⟶ X` keeps the bounds on the minors, with the ideals replaced by
their inverse images. This requires the `g^* I_{r, j}` and `g^* J_{n, j}` to be the inverse image
ideals, which holds when these ideals and their inverse images are ideals of effective Cartier
divisors. -/
theorem isMinorBounded.pullback {C : ModificationChain n U} (hC : isMinorBounded I J C) (g : Y ⟶ X)
    {W : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    [∀ r j, IsIso ((I r j).pullbackSheafHom g)] [∀ j, IsIso ((J n j).pullbackSheafHom g)] :
    isMinorBounded (fun r j ↦ (I r j).comap g) (fun r j ↦ (J r j).comap g)
      ((ModificationChain.pullback g h).obj C) := fun j ↦ by
  simp only [pullback_obj_modification_hom, pullback_obj_modification_inv]
  exact ⟨fun r ↦ (hasPolesBoundedByDiv_exteriorPowerOpenHom_pullbackOpenHom_iff g (h j) _ r).mpr
      (((hC j).1 r).pullbackOpenHom g (h j)),
    (hasPolesBoundedByDiv_exteriorPowerOpenHom_pullbackOpenHom_iff g (h j) _ n).mpr
      ((hC j).2.pullbackOpenHom g (h j))⟩

/-- **Bounds on the minors multiply along a chain.** If a chain satisfies the bounds on the minors
given by `I` and `J`, then the exterior powers `⋀ʳ` of the composite `E_a ⤳ E_b` have poles bounded
by the product of the `I r l` with `a ≤ l < b` divided by that of the `J r l`, and the `n`-th
exterior power of its inverse satisfies the opposite bound. -/
theorem isMinorBounded.composite {C : ModificationChain n U} (hC : isMinorBounded I J C)
    (W : X.Opens) {a b : Fin (k + 1)} (hab : a ≤ b)
    (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) :
    (∀ r, (toModuleHom (exteriorPowerOpenHom r (C.composite W hab hW).hom)).HasPolesBoundedByDiv
        (∏ l with a ≤ l.castSucc ∧ l.castSucc < b, I r l)
        (∏ l with a ≤ l.castSucc ∧ l.castSucc < b, J r l)) ∧
      (toModuleHom (exteriorPowerOpenHom n (C.composite W hab hW).inv)).HasPolesBoundedByDiv
        (∏ l with a ≤ l.castSucc ∧ l.castSucc < b, J n l)
        (∏ l with a ≤ l.castSucc ∧ l.castSucc < b, I n l) := by
  induction a, b, hab using Fin.le_induction_castSucc with
  | refl a =>
    have h (l : Fin k) : ¬(a ≤ l.castSucc ∧ l.castSucc < a) := fun h ↦ h.1.not_gt h.2
    simp only [composite_self, Iso.refl_hom, Iso.refl_inv, h, Finset.filter_false,
      Finset.prod_empty, ← (FiniteLocallyFreeSheaf.pullback (ι W)).map_id, exteriorPowerOpenHom_map]
    exact ⟨fun _ ↦ hasPolesBoundedByDiv_toModuleHom_map le_rfl _,
      hasPolesBoundedByDiv_toModuleHom_map le_rfl _⟩
  | succ a l hal ih =>
    obtain ⟨h₁, h₂⟩ := ih fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ)
    have hl := hW l hal l.castSucc_lt_succ
    have hl₁ r := ((hC l).1 r).restrictOpenHom hl
    have hl₂ := (hC l).2.restrictOpenHom hl
    simp only [restrictOpenHom_exteriorPowerOpenHom] at hl₁ hl₂
    simp only [composite_succ C W l hal, Fin.filter_le_castSucc_lt_succ_eq_insert hal,
      Finset.prod_insert (by simp : l ∉ ({l' | a ≤ l'.castSucc ∧ l'.castSucc < l.castSucc} :
        Finset (Fin k)))]
    constructor
    · intro r
      rw [Iso.trans_hom, asIso_hom, exteriorPowerOpenHom_comp, mul_comm, mul_comm (J r l)]
      exact (h₁ r).toModuleHom_comp (hl₁ r)
    · rw [Iso.trans_inv, asIso_inv, ← restrictOpenHom_inv, IsIso.Iso.inv_hom,
        exteriorPowerOpenHom_comp]
      exact hl₂.toModuleHom_comp h₂

/-- **Forgetting intermediate bundles.** If a chain satisfies the bounds on the minors given by `I`
and `J`, then the chain `E_{s 0} ⤳ ⋯ ⤳ E_{s k'}` satisfies those given by the products of the `I r l`
and of the `J r l` with `s j ≤ l < s (j + 1)`. -/
theorem isMinorBounded.coarsen {C : ModificationChain n U} (hC : isMinorBounded I J C)
    {k' : ℕ} {V : Fin k' → X.Opens} (s : Fin (k' + 1) →o Fin (k + 1))
    (hV : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ →
      V j ≤ U l) :
    isMinorBounded
      (fun r j ↦ ∏ l with s j.castSucc ≤ l.castSucc ∧ l.castSucc < s j.succ, I r l)
      (fun r j ↦ ∏ l with s j.castSucc ≤ l.castSucc ∧ l.castSucc < s j.succ, J r l)
      ((ModificationChain.coarsen s hV).obj C) := fun j ↦ by
  rw [coarsen_obj_modification]
  exact hC.composite (V j) (s.monotone.imp j.castSucc_le_succ) (hV j)

/-- **Bounds on the minors of a chain are closed conditions on the base.** Let `L_{r, j}` be ideal
sheaves on `X` such that the poles of the exterior powers `⋀ʳ` of the modifications of a chain are
bounded by `I_{r, j} * L_{r, j}` and those of the `n`-th exterior powers of their inverses by
`J_{n, j} * L_{n, j}`. Suppose that the `J_{r, j} * L_{r, j}` and the `I_{n, j} * L_{n, j}` are
ideal sheaves of relative effective Cartier divisors on `X` over `S` which are finite and of finite
presentation over `S`. Then there is an ideal sheaf `K` on `S` such that, for every base change `X'`
of `X` along a morphism `t : S' ⟶ S` and all scheme-theoretically dense opens
`W_j` of `X'` over `U_j` with quasi-compact inclusions, the pullback of the chain to the `W_j`
satisfies the bounds given by the inverse images of the `I_{r, j}` and `J_{r, j}` if and only if `t`
factors through `V(K)`. -/
theorem exists_forall_isMinorBounded_pullback_iff {S : Scheme.{u}} {π : X ⟶ S}
    {L : ℕ → Fin k → X.IdealSheafData}
    (hI : ∀ j, (I n j * L n j).IsRelativeEffectiveCartier π)
    (hJ : ∀ r j, (J r j * L r j).IsRelativeEffectiveCartier π)
    [∀ j, IsFinite ((I n j * L n j).subschemeι ≫ π)]
    [∀ r j, IsFinite ((J r j * L r j).subschemeι ≫ π)]
    [∀ j, LocallyOfFinitePresentation ((I n j * L n j).subschemeι ≫ π)]
    [∀ r j, LocallyOfFinitePresentation ((J r j * L r j).subschemeι ≫ π)]
    {C : ModificationChain n U}
    (hC : ∀ r j, (toModuleHom (exteriorPowerOpenHom r (C.modification j).hom)).HasPolesBoundedBy
      (I r j * L r j))
    (hC' : ∀ j, (toModuleHom (exteriorPowerOpenHom n (C.modification j).inv)).HasPolesBoundedBy
      (J n j * L n j)) :
    ∃ K : S.IdealSheafData, ∀ {S' X' : Scheme.{u}} {t : S' ⟶ S} {g : X' ⟶ X} {π' : X' ⟶ S'}
      (_ : IsPullback g π' π t) {W : Fin k → X'.Opens} (hW : ∀ j, W j ≤ g ⁻¹ᵁ U j)
      [∀ j, QuasiCompact (ι (W j))] [∀ j, IsSchemeTheoreticallyDominant (ι (W j))],
      isMinorBounded (fun r j ↦ (I r j).comap g) (fun r j ↦ (J r j).comap g)
        ((ModificationChain.pullback g hW).obj C) ↔ K ≤ t.ker := by
  choose K hK using fun r j ↦
    exists_forall_hasPolesBoundedByDiv_pullbackOpenHom_iff (hJ r j) (hC r j)
  choose K' hK' using fun j ↦
    exists_forall_hasPolesBoundedByDiv_pullbackOpenHom_iff (hI j) (hC' j)
  refine ⟨⨆ j, (⨆ r, K r j) ⊔ K' j, fun H W hW _ _ ↦ ?_⟩
  simp only [isMinorBounded_iff, pullback_obj_modification_hom, pullback_obj_modification_inv,
    iSup_le_iff, sup_le_iff]
  exact forall_congr' fun j ↦ and_congr
    (forall_congr' fun r ↦ (hasPolesBoundedByDiv_exteriorPowerOpenHom_pullbackOpenHom_iff
      _ (hW j) _ r).trans (hK r j H (hW j)))
    ((hasPolesBoundedByDiv_exteriorPowerOpenHom_pullbackOpenHom_iff
      _ (hW j) _ n).trans (hK' j H (hW j)))

end ModificationChain

end TauCeti.AlgebraicGeometry
