/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
public import TauCeti.RingTheory.Valuation.PeriodTruncation.Basic

/-!
# Filtered Frobenius module structure on period truncations

Fontaine's truncated valuation ring `A(E) = v.PeriodTruncation p r` becomes a filtered Frobenius
module over any commutative ring `Λ` equipped with a Frobenius lift `σ` and a ring homomorphism
`f : Λ →+* v.integer`:
* `Fil^i A(E)` is `⊤` for `i ≤ 0` and `v.periodFiltration p r i.toNat` for `i ≥ 0` (so
  `Fil^i = 0` for `i > r`).
* `φ^i` is `v.periodFrobenius p r i.toNat` for `i ≥ 0` and `0` for `i < 0`. Because `A(E)` is
  killed by `p`, both `φ^i|_{Fil^{i+1}}` and `p • φ^{i+1}` vanish, so the compatibility
  `φ^i = p • φ^{i+1}` holds unconditionally.

Every valuation-compatible field map `g : E →+* E'` intertwining the structural maps
`Λ →+* v.integer` induces a morphism `A(E) ⟶ A(E')` of filtered Frobenius modules, functorially
in `g`.

## Main definitions

* `Valuation.periodTruncationModule`: `v.PeriodTruncation p r` as a `FilteredFrobeniusModule` over
  `(Λ, σ, p)`.
* `Valuation.periodTruncationModuleEquiv`: the additive equivalence between
  `v.periodTruncationModule p r ...` and `v.PeriodTruncation p r`.
* `Valuation.PeriodTruncation.mapHom`: functoriality of `periodTruncationModule` in `E`.

## Main results

* `Valuation.isSupportedIn_periodTruncationModule`: `v.periodTruncationModule` is supported in
  `[0, r]`.
* `Valuation.nsmul_periodTruncationModule_eq_zero`: `v.periodTruncationModule` is killed by `p`.
* `Valuation.PeriodTruncation.mapHom_id`, `Valuation.PeriodTruncation.mapHom_comp`: functoriality
  laws.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), §3.2, pp. 8–9.
-/

public section

open CategoryTheory

/-! ### `FilteredFrobeniusModule` structure on `Valuation.PeriodTruncation` -/

namespace Valuation

section ModuleDef

variable {E Γ₀ Λ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation E Γ₀) (p r : ℕ) [hp : Fact p.Prime] [CommRing Λ] {σ : Λ →+* Λ}

/-- Fontaine's truncated valuation ring `v.PeriodTruncation p r` packaged as a
`TauCeti.FilteredFrobeniusModule σ (p : Λ)` via a ring homomorphism `f : Λ →+* v.integer` and a
Frobenius lift `σ` on `Λ`. -/
noncomputable def periodTruncationModule (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
    (hr : r + 1 < p) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ) (f : Λ →+* v.integer) :
    TauCeti.FilteredFrobeniusModule σ (p : Λ) :=
  letI : Module Λ (v.PeriodTruncation p r) :=
    ((Ideal.Quotient.mk (v.periodIdeal p r)).comp f).toModule
  { toModuleCat := ModuleCat.of Λ (v.PeriodTruncation p r)
    fil i :=
      { toAddSubmonoid := (v.periodFiltration p r i.toNat).toAddSubmonoid
        smul_mem' _ _ hx := Ideal.mul_mem_left _ _ hx }
    fil_antitone _ _ hab := v.periodFiltration_antitone (Int.toNat_le_toNat hab)
    iSup_fil := by
      refine top_le_iff.1 (le_iSup_of_le (0 : ℤ) ?_)
      intro x _
      exact (v.periodFiltration_zero (p := p) (r := r)).symm ▸ (Submodule.mem_top : x ∈ ⊤)
    iInf_fil := by
      refine le_bot_iff.1 (iInf_le_of_le (r + 1 : ℕ) ?_)
      intro x (hx : x ∈ v.periodFiltration p r ((r + 1 : ℕ) : ℤ).toNat)
      simpa [v.periodFiltration_eq_bot hp0 hp1 hr (Nat.lt_succ_self r)] using hx
    phi i :=
      if 0 ≤ i then
        { toFun a := v.periodFrobenius p r i.toNat ⟨a.val, a.property⟩
          map_add' a b :=
            v.periodFrobenius_add hp0 hp1 hr ⟨a.val, a.property⟩ ⟨b.val, b.property⟩
          map_smul' c a :=
            v.periodFrobenius_smul_of_isFrobeniusLift hp0 hp1 hr hσ f c ⟨a.val, a.property⟩ }
      else 0
    phi_succ i x hx := by
      have hpA : CharP (v.PeriodTruncation p r) p := v.charP_periodTruncation hp0 hp1 hr
      have hrhs : ∀ y : v.PeriodTruncation p r, (p : Λ) • y = 0 := fun y => by
        rw [RingHom.toModule_smul, RingHom.comp_apply, map_natCast, map_natCast,
          CharP.cast_eq_zero, zero_mul]
      rw [hrhs]
      by_cases hi : 0 ≤ i
      · have hi1 : (i + 1).toNat = i.toNat + 1 := by omega
        have hsub : v.periodFiltration p r (i + 1).toNat ≤ v.periodFiltration p r i.toNat :=
          v.periodFiltration_antitone (by omega)
        simp only [hi, ↓reduceIte]
        exact v.periodFrobenius_eq_zero_of_mem_succ hp0 hp1 hr ⟨x, hsub hx⟩ (hi1 ▸ hx)
      · simp [hi] }

section PeriodTruncationModuleLemmas

variable {v p r} {σ : Λ →+* Λ} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ) (f : Λ →+* v.integer)

/-- The canonical additive group isomorphism identifying `v.periodTruncationModule` with
`v.PeriodTruncation p r`. -/
noncomputable def periodTruncationModuleEquiv :
    v.periodTruncationModule p r hp0 hp1 hr hσ f ≃+ v.PeriodTruncation p r :=
  AddEquiv.refl _

@[simp]
theorem periodTruncationModule_smul (w : Λ)
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) :
    periodTruncationModuleEquiv hp0 hp1 hr hσ f (w • x) =
      Ideal.Quotient.mk (v.periodIdeal p r) (f w) *
        periodTruncationModuleEquiv hp0 hp1 hr hσ f x := by
  rfl

@[simp]
theorem mem_periodTruncationModule_fil (i : ℤ)
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) :
    x ∈ (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i ↔
      periodTruncationModuleEquiv hp0 hp1 hr hσ f x ∈ v.periodFiltration p r i.toNat := by
  exact Iff.rfl

theorem mem_periodTruncationModule_fil_natCast (i : ℕ)
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) :
    x ∈ (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i ↔
      periodTruncationModuleEquiv hp0 hp1 hr hσ f x ∈ v.periodFiltration p r i := by
  exact Iff.rfl

/-- `v.periodTruncationModule p r` is supported in `[0, r]`. -/
theorem isSupportedIn_periodTruncationModule :
    (v.periodTruncationModule p r hp0 hp1 hr hσ f).IsSupportedIn 0 r := by
  rw [TauCeti.FilteredFrobeniusModule.isSupportedIn_iff]
  refine ⟨top_le_iff.1 fun x _ => ?_, le_bot_iff.1 fun x hx => ?_⟩
  · rw [mem_periodTruncationModule_fil]
    simp [v.periodFiltration_zero (p := p) (r := r)]
  · rw [Submodule.mem_bot]
    apply (periodTruncationModuleEquiv hp0 hp1 hr hσ f).injective
    rw [map_zero]
    rw [mem_periodTruncationModule_fil] at hx
    simpa [v.periodFiltration_eq_bot hp0 hp1 hr (Nat.lt_succ_self r)] using hx

theorem periodTruncationModule_phi_of_nonneg {i : ℤ} (hi : 0 ≤ i)
    (x : (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i) :
    periodTruncationModuleEquiv hp0 hp1 hr hσ f
        ((v.periodTruncationModule p r hp0 hp1 hr hσ f).phi i x) =
      v.periodFrobenius p r i.toNat
        ⟨periodTruncationModuleEquiv hp0 hp1 hr hσ f x.val,
          (mem_periodTruncationModule_fil hp0 hp1 hr hσ f i x.val).1 x.property⟩ := by
  simp only [periodTruncationModule, hi, ↓reduceIte]
  rfl

@[simp]
theorem periodTruncationModule_phi_natCast (i : ℕ)
    (x : (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i) :
    periodTruncationModuleEquiv hp0 hp1 hr hσ f
        ((v.periodTruncationModule p r hp0 hp1 hr hσ f).phi i x) =
      v.periodFrobenius p r i
        ⟨periodTruncationModuleEquiv hp0 hp1 hr hσ f x.val,
          (mem_periodTruncationModule_fil_natCast hp0 hp1 hr hσ f i x.val).1 x.property⟩ :=
  periodTruncationModule_phi_of_nonneg hp0 hp1 hr hσ f (Int.natCast_nonneg i) x

theorem periodTruncationModule_phi_of_neg {i : ℤ} (hi : i < 0)
    (x : (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i) :
    (v.periodTruncationModule p r hp0 hp1 hr hσ f).phi i x = 0 := by
  simp only [periodTruncationModule, not_le.2 hi, ↓reduceIte]
  rfl

/-- `v.periodTruncationModule` is killed by `p : ℕ`. -/
theorem nsmul_periodTruncationModule_eq_zero
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) : p • x = 0 := by
  have hpA : CharP (v.PeriodTruncation p r) p := v.charP_periodTruncation hp0 hp1 hr
  apply (periodTruncationModuleEquiv hp0 hp1 hr hσ f).injective
  rw [map_nsmul, map_zero, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

end PeriodTruncationModuleLemmas

end ModuleDef

namespace PeriodTruncation

section Functoriality

universe uE

variable {E E' E'' : Type uE} {Γ₀ Γ₀' Γ₀'' Λ : Type*} [Field E] [Field E'] [Field E'']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  [LinearOrderedCommGroupWithZero Γ₀'']
  {v : Valuation E Γ₀} {v' : Valuation E' Γ₀'} {v'' : Valuation E'' Γ₀''}
  {p r : ℕ} [hp : Fact p.Prime] [CommRing Λ] {σ : Λ →+* Λ}
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ)

/-- A valuation-compatible field map `g : E →+* E'` intertwining `f : Λ →+* v.integer` and
`f' : Λ →+* v'.integer` induces a morphism of filtered Frobenius modules `A(E) ⟶ A(E')`. -/
noncomputable def mapHom (f : Λ →+* v.integer) (f' : Λ →+* v'.integer)
    (g : E →+* E') (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : Λ, (f' w : E') = g (f w)) :
    v.periodTruncationModule p r hp0 hp1 hr hσ f ⟶
      v'.periodTruncationModule p r
        (fun h => hp0 (g.injective ((map_natCast g p).trans (h.trans g.map_zero.symm))))
        (map_natCast g p ▸ hg.lt_one_iff_lt_one.2 hp1) hr hσ f' :=
  let hp0' : (p : E') ≠ 0 :=
    fun h => hp0 (g.injective ((map_natCast g p).trans (h.trans g.map_zero.symm)))
  let hp1' : v' (p : E') < 1 := map_natCast g p ▸ hg.lt_one_iff_lt_one.2 hp1
  let e := periodTruncationModuleEquiv hp0 hp1 hr hσ f
  let e' := periodTruncationModuleEquiv hp0' hp1' hr hσ f'
  let mapLin :
      v.periodTruncationModule p r hp0 hp1 hr hσ f →ₗ[Λ]
        v'.periodTruncationModule p r hp0' hp1' hr hσ f' :=
    { toFun x := e'.symm (map p r g hg (e x))
      map_add' x y := by simp
      map_smul' w x := by
        have hfw : integerMap g hg (f w) = f' w :=
          Subtype.ext ((coe_integerMap_apply g hg (f w)).trans (hf w).symm)
        apply e'.injective
        dsimp only [e, e']
        simp only [RingHom.id_apply, periodTruncationModule_smul,
          AddEquiv.apply_symm_apply, map_mul, map_mk, hfw] }
  { hom := mapLin
    map_fil i x hx := by
      rw [Submodule.mem_comap, mem_periodTruncationModule_fil]
      rw [mem_periodTruncationModule_fil] at hx
      have hfx : e' (mapLin x) = map p r g hg (e x) := e'.apply_symm_apply _
      dsimp only [e'] at hfx
      rw [hfx]
      exact periodFiltration_le_comap_map hg i.toNat hx
    hom_phi i x hx := by
      apply e'.injective
      by_cases hi : 0 ≤ i
      · have hmem_rhs : e x ∈ v.periodFiltration p r i.toNat :=
          (mem_periodTruncationModule_fil hp0 hp1 hr hσ f i x).1 hx
        dsimp only [mapLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e'.apply_symm_apply, periodTruncationModule_phi_of_nonneg hp0 hp1 hr hσ f hi ⟨x, hx⟩,
          periodTruncationModule_phi_of_nonneg hp0' hp1' hr hσ f' hi]
        refine (map_periodFrobenius hp0 hp1 hr hg ⟨e x, hmem_rhs⟩).trans ?_
        exact congrArg (v'.periodFrobenius p r i.toNat)
          (Subtype.ext (e'.apply_symm_apply _).symm)
      · have hi' : i < 0 := lt_of_not_ge hi
        rw [periodTruncationModule_phi_of_neg hp0 hp1 hr hσ f hi',
          periodTruncationModule_phi_of_neg hp0' hp1' hr hσ f' hi', map_zero, map_zero] }

@[simp]
theorem mapHom_hom (f : Λ →+* v.integer) (f' : Λ →+* v'.integer)
    (g : E →+* E') (hg : (v'.comap g).IsEquiv v) (hf : ∀ w : Λ, (f' w : E') = g (f w))
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) :
    (mapHom hp0 hp1 hr hσ f f' g hg hf).hom x =
      (periodTruncationModuleEquiv _ _ hr hσ f').symm
        (map p r g hg (periodTruncationModuleEquiv hp0 hp1 hr hσ f x)) := by
  rfl

@[simp]
theorem mapHom_id (f : Λ →+* v.integer) (hg : (v.comap (RingHom.id E)).IsEquiv v) :
    mapHom hp0 hp1 hr hσ f f (RingHom.id E) hg (fun _ => rfl) = 𝟙 _ := by
  ext x
  apply (periodTruncationModuleEquiv hp0 hp1 hr hσ f).injective
  simp only [TauCeti.FilteredFrobeniusModule.hom_id, LinearMap.id_apply, mapHom_hom,
    AddEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (map_id hg) _

theorem mapHom_comp (f : Λ →+* v.integer) (f' : Λ →+* v'.integer) (f'' : Λ →+* v''.integer)
    (g : E →+* E') (g' : E' →+* E'')
    (hg : (v'.comap g).IsEquiv v) (hg' : (v''.comap g').IsEquiv v')
    (hgg' : (v''.comap (g'.comp g)).IsEquiv v)
    (hf : ∀ w : Λ, (f' w : E') = g (f w)) (hf' : ∀ w : Λ, (f'' w : E'') = g' (f' w)) :
    mapHom hp0 hp1 hr hσ f f'' (g'.comp g) hgg'
        (fun w => (hf' w).trans (congrArg g' (hf w))) =
      mapHom hp0 hp1 hr hσ f f' g hg hf ≫
        mapHom _ _ hr hσ f' f'' g' hg' hf' := by
  ext x
  apply (periodTruncationModuleEquiv _ _ hr hσ f'').injective
  simp only [TauCeti.FilteredFrobeniusModule.hom_comp, LinearMap.comp_apply, mapHom_hom,
    AddEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (map_comp hg hg' hgg') _

end Functoriality

end PeriodTruncation

end Valuation
