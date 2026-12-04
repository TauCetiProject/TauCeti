/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.CategoryTheory.Abelian.Tower.ImageTower
public import TauCeti.Examples.CategoryTheory.Preadditive.Tower.Lim

/-!
# Check: the terms of Boardman's sequence for the tower `ℤ ← ℤ ← ⋯` with transitions `×p`

Let `p` be a prime and `A` the tower `ℤ ← ℤ ← ⋯` whose transitions are multiplication by `p`. Its
transitions are injective, so `Im^r A^s = p^r ℤ` is isomorphic to `A^{s+r}`, and the image tower at
`s` is the tower `A` itself. Hence

* `Q^s = lim_r Im^r A^s = 0` and `RQ^s = lim¹_r Im^r A^s ≅ ℤ_[p] ⧸ ℤ`;
* the transition `RQ^{s+1} ⟶ RQ^s` is induced by multiplication by `p`, and is an isomorphism,
  since multiplication by `p` is bijective on `ℤ_[p] ⧸ ℤ`;
* so Boardman's sequence `0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0` has terms
  `0`, `ℤ_[p] ⧸ ℤ` and `ℤ_[p] ⧸ ℤ`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.Examples.BoardmanMultiplication

variable (p : ℕ)

/-- The tower `ℤ ← ℤ ← ⋯` whose transitions are multiplication by `p`. -/
noncomputable abbrev mulTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  ModuleTower.multiplicationTower (p : ℤ)

/-- Every one-step transition of `mulTower p` is multiplication by `p`. -/
theorem mulTower_map {m k : ℕ} (h : m ≤ k) (hk : k = m + 1) :
    (mulTower p).map (homOfLE h).op = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (p : ℤ)) := by
  subst hk
  exact Functor.ofOpSequence_map_homOfLE_succ _ _

/-- Dropping the first `s` terms of `mulTower p` gives `mulTower p` back. -/
noncomputable def towerShiftIso (s : ℕ) : (mulTower p).towerShift s ≅ mulTower p where
  hom := NatTrans.ofOpSequence (fun _ ↦ 𝟙 _) fun r ↦ by
    rw [Functor.towerShift_map, mulTower_map p _ rfl, mulTower_map p _ (by lia)]
    rfl
  inv := NatTrans.ofOpSequence (fun _ ↦ 𝟙 _) fun r ↦ by
    rw [Functor.towerShift_map, mulTower_map p _ rfl, mulTower_map p _ (by lia)]
    rfl
  hom_inv_id := by
    ext
    rfl
  inv_hom_id := by
    ext
    rfl

/-- Under `towerShiftIso`, the morphism of shifted towers given by the transitions is
multiplication by `p`. -/
theorem towerShiftMap_eq (s : ℕ) :
    (mulTower p).towerShiftMap s =
      (towerShiftIso p (s + 1)).hom ≫ ((p : ℤ) • 𝟙 (mulTower p)) ≫ (towerShiftIso p s).inv := by
  refine NatTrans.ext (funext fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun (x : ℤ) ↦ ?_))
  rw [Functor.towerShiftMap_app, mulTower_map p _ (by lia)]
  change x * p = (p : ℤ) • x
  rw [smul_eq_mul, mul_comm]

variable [Fact p.Prime]

/-- The transitions of `mulTower p` are injective. -/
theorem mono_mulTower_map (n : ℕ) : Mono ((mulTower p).map (homOfLE (Nat.le_succ n)).op) := by
  have : Mono (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (p : ℤ))) :=
    (ModuleCat.mono_iff_injective _).2 fun (x y : ℤ) (h : x * p = y * p) ↦
      mul_right_cancel₀ (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h
  rw [mulTower_map p _ rfl]
  exact this

/-- Multiplication by `p` is bijective on `ℤ_[p] ⧸ ℤ`. -/
theorem bijective_zsmul_padicInt_quotient :
    Function.Bijective fun x : ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range ↦ (p : ℤ) • x := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(injective_iff_map_eq_zero
    (zsmulAddGroupHom (α := ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) (p : ℤ))).2 ?_, ?_⟩
  · rintro ⟨y⟩ h
    change ((((p : ℤ) • y : ℤ_[p]) : ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range)) = 0 at h
    obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    replace hm : (m : ℤ_[p]) = p * y := by simpa [zsmul_eq_mul] using hm
    have hdvd : (p : ℤ) ∣ m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast (PadicInt.toZMod (p := p)), hm,
        map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    obtain ⟨k, rfl⟩ := hdvd
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨k, mul_left_cancel₀ hp ?_⟩
    simpa [zsmul_eq_mul] using hm
  · intro x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hn
    obtain ⟨y, hy⟩ := hn
    refine ⟨(y : ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range), ?_⟩
    change (((p : ℤ) • y : ℤ_[p]) : ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) = x
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ⟨-(n : ℤ), ?_⟩
    simp only [Int.coe_castAddHom, Int.cast_neg, Int.cast_natCast, zsmul_eq_mul]
    rw [mul_comm, hy]
    ring

/-- `RQ^s = lim¹_r Im^r A^s ≅ ℤ_[p] ⧸ ℤ` for the tower `A = mulTower p`. -/
noncomputable def boardmanRQObjIso (s : ℕ) :
    (mulTower p).boardmanRQ.obj (op s) ≅
      ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) :=
  Functor.boardmanRQObjIsoOfMono (mono_mulTower_map p) s ≪≫
    Functor.towerLimOneMapIso (towerShiftIso p s) ≪≫
      TowerLimExamples.towerLimOneMultiplicationTowerIso p

/-- `Q^s = lim_r Im^r A^s = 0` for the tower `A = mulTower p`. -/
theorem isZero_boardmanQ_obj (s : ℕ) : IsZero ((mulTower p).boardmanQ.obj (op s)) :=
  (TowerLimExamples.isZero_towerLim_multiplicationTower p).of_iso
    (Functor.boardmanQObjIsoOfMono (mono_mulTower_map p) s ≪≫
      Functor.towerLimMapIso (towerShiftIso p s))

/-- Multiplication by `p` is an isomorphism of `lim¹` of `mulTower p`. -/
theorem isIso_zsmul_towerLimOne :
    IsIso ((p : ℤ) • 𝟙 (mulTower p).towerLimOne) := by
  let e := TowerLimExamples.towerLimOneMultiplicationTowerIso p
  have h : (p : ℤ) • 𝟙 (mulTower p).towerLimOne = e.hom ≫ ((p : ℤ) • 𝟙 _) ≫ e.inv := by
    simp
  have : IsIso ((p : ℤ) • 𝟙 (ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_zsmul_padicInt_quotient p)
  rw [h]
  infer_instance

/-- The transitions `RQ^{s+1} ⟶ RQ^s` of the tower `A = mulTower p` are isomorphisms. -/
theorem isIso_boardmanRQ_map (s : ℕ) :
    IsIso ((mulTower p).boardmanRQ.map (homOfLE (Nat.le_succ s)).op) := by
  have := isIso_zsmul_towerLimOne p
  rw [Functor.boardmanRQ_map_succ_eq_of_mono (mono_mulTower_map p), towerShiftMap_eq,
    Functor.towerLimOneMap_comp, Functor.towerLimOneMap_comp, Functor.towerLimOneMap_zsmul,
    Functor.towerLimOneMap_id]
  infer_instance

/-- `lim_s RQ^s ≅ ℤ_[p] ⧸ ℤ` for the tower `A = mulTower p`: the transitions of `RQ` are
isomorphisms, so the projection `lim_s RQ^s ⟶ RQ^0` is an isomorphism. -/
noncomputable def boardmanRQTowerLimIso :
    (mulTower p).boardmanRQ.towerLim ≅ ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) :=
  have := Functor.isIso_towerLimCone_π_app _ (isIso_boardmanRQ_map p) 0
  asIso ((mulTower p).boardmanRQ.towerLimCone.π.app (op 0)) ≪≫ boardmanRQObjIso p 0

/-- The terms of Boardman's sequence `0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0` for the tower
`A = mulTower p` are `0`, `ℤ_[p] ⧸ ℤ` and `ℤ_[p] ⧸ ℤ`. -/
theorem boardman_mulTower :
    IsZero (mulTower p).boardmanQ.towerLimOne ∧
      Nonempty ((mulTower p).towerLimOne ≅
        ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range)) ∧
      Nonempty ((mulTower p).boardmanRQ.towerLim ≅
        ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range)) :=
  ⟨(Functor.isProZero_of_isZero (Functor.isZero _ fun s ↦
      isZero_boardmanQ_obj p s.unop)).isZero_towerLimOne,
    ⟨TowerLimExamples.towerLimOneMultiplicationTowerIso p⟩, ⟨boardmanRQTowerLimIso p⟩⟩

end TauCeti.Examples.BoardmanMultiplication
