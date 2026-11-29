/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
public import TauCeti.RingTheory.Valuation.PeriodTruncation
public import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Filtered Frobenius module structure on period truncations and filtered bases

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

For a filtered Frobenius module `M` over `W(k)` (with `k` perfect of characteristic `p`) that is
killed by `p`, of finite length (`Module.Finite`), and supported in `[0, r]`, the quotient action of
`W(k) ⧸ (p) ≃+* k` turns `M` into a finite-dimensional `k`-vector space with a filtration
`M = Fil^0 M ⊇ … ⊇ Fil^(r+1) M = 0`. Such a module admits a filtered `k`-basis `(e_t)` with
weights `i_t ∈ [0, r]` (`TauCeti.FilteredFrobeniusModule.FilteredBasis`), and when `M` is
generating (`M.IsGenerating`), the associated Frobenius matrix `(λ_{st})` with
`φ^{i_t}(e_t) = ∑_s λ_{st} e_s` is invertible (`FilteredBasis.isUnit_det_frobMatrix`).

## Main definitions

* `Valuation.periodTruncationModule`: `v.PeriodTruncation p r` as a `FilteredFrobeniusModule` over
  `(Λ, σ, p)`.
* `Valuation.PeriodTruncation.mapHom`: functoriality of `periodTruncationModule` in `E`.
* `TauCeti.FilteredFrobeniusModule.zmodModuleHom`: the `𝔽_p = ZMod p`-vector space structure on
  `M ⟶ N` when `N` is killed by `p`.
* `TauCeti.FilteredFrobeniusModule.FilteredBasis`: a `k`-basis adapted to the filtration of a
  `p`-torsion object supported in `[0, r]`.
* `TauCeti.FilteredFrobeniusModule.FilteredBasis.frobMatrix`: the Frobenius matrix `(λ_{st})` with
  `φ^{weight t}(basis t) = ∑ s, λ s t • basis s`.

## Main results

* `Valuation.PeriodTruncation.mapHom_id`, `Valuation.PeriodTruncation.mapHom_comp`: functoriality
  laws.
* `TauCeti.FilteredFrobeniusModule.exists_filteredBasis`: existence of a filtered basis for any
  `p`-torsion finite `W(k)`-module supported in `[0, r]`.
* `TauCeti.FilteredFrobeniusModule.FilteredBasis.isUnit_det_frobMatrix`: invertibility of the
  Frobenius matrix when `M` is generating.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), §§3.2 and 3.4, pp. 8–9.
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
@[expose]
noncomputable def periodTruncationModule (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
    (hr : r + 1 < p) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ) (f : Λ →+* v.integer) :
    TauCeti.FilteredFrobeniusModule σ (p : Λ) :=
  letI : Module Λ (v.PeriodTruncation p r) :=
    Module.compHom (v.PeriodTruncation p r) ((Ideal.Quotient.mk (v.periodIdeal p r)).comp f)
  { toModuleCat := ModuleCat.of Λ (v.PeriodTruncation p r)
    fil i :=
      { toAddSubmonoid := (v.periodFiltration p r i.toNat).toAddSubmonoid
        smul_mem' _ _ hx := Ideal.mul_mem_left _ _ hx }
    fil_antitone _ _ hab := v.periodFiltration_antitone (Int.toNat_le_toNat hab)
    iSup_fil := by
      refine top_le_iff.1 (le_iSup_of_le (0 : ℤ) ?_)
      intro x _
      change x ∈ v.periodFiltration p r (0 : ℤ).toNat
      simp
    iInf_fil := by
      refine le_bot_iff.1 (iInf_le_of_le (r + 1 : ℕ) ?_)
      intro x hx
      change x ∈ v.periodFiltration p r ((r + 1 : ℕ) : ℤ).toNat at hx
      change x = 0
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
      have hrhs : ∀ y : v.PeriodTruncation p r, (p : Λ) • y = 0 := by
        intro y
        change (Ideal.Quotient.mk (v.periodIdeal p r) (f p)) * y = 0
        simp [CharP.cast_eq_zero]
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

@[simp]
theorem periodTruncationModule_smul (w : Λ)
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) :
    (w • x : v.PeriodTruncation p r) =
      Mul.mul (α := v.PeriodTruncation p r) (Ideal.Quotient.mk (v.periodIdeal p r) (f w)) x :=
  rfl

@[simp]
theorem mem_periodTruncationModule_fil (i : ℤ) (x : v.PeriodTruncation p r) :
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) ∈
        (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i ↔
      x ∈ v.periodFiltration p r i.toNat :=
  Iff.rfl

theorem periodTruncationModule_fil_natCast (i : ℕ) (x : v.PeriodTruncation p r) :
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) ∈
        (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i ↔
      x ∈ v.periodFiltration p r i :=
  Iff.rfl

theorem periodTruncationModule_phi_of_nonneg {i : ℤ} (hi : 0 ≤ i)
    (x : (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i) :
    ((v.periodTruncationModule p r hp0 hp1 hr hσ f).phi i x : v.PeriodTruncation p r) =
      v.periodFrobenius p r i.toNat ⟨x.val, x.property⟩ := by
  simp only [periodTruncationModule, hi, ↓reduceIte]
  rfl

@[simp]
theorem periodTruncationModule_phi_natCast (i : ℕ)
    (x : (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i) :
    ((v.periodTruncationModule p r hp0 hp1 hr hσ f).phi i x : v.PeriodTruncation p r) =
      v.periodFrobenius p r i ⟨x.val, x.property⟩ :=
  periodTruncationModule_phi_of_nonneg hp0 hp1 hr hσ f (Int.natCast_nonneg i) x

theorem periodTruncationModule_phi_of_neg {i : ℤ} (hi : i < 0)
    (x : (v.periodTruncationModule p r hp0 hp1 hr hσ f).fil i) :
    (v.periodTruncationModule p r hp0 hp1 hr hσ f).phi i x = 0 := by
  simp only [periodTruncationModule, not_le.2 hi, ↓reduceIte]
  rfl

theorem nsmul_periodTruncationModule_eq_zero
    (x : v.periodTruncationModule p r hp0 hp1 hr hσ f) : p • x = 0 := by
  have hpA : CharP (v.PeriodTruncation p r) p := v.charP_periodTruncation hp0 hp1 hr
  let y : v.PeriodTruncation p r := x
  change p • y = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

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
@[expose]
noncomputable def mapHom (f : Λ →+* v.integer) (f' : Λ →+* v'.integer)
    (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
    (g : E →+* E') (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : Λ, (f' w : E') = g (f w)) :
    v.periodTruncationModule p r hp0 hp1 hr hσ f ⟶
      v'.periodTruncationModule p r hp0' hp1' hr hσ f' where
  hom :=
    { toFun := map p r g hg
      map_add' := map_add _
      map_smul' w x := by
        let xA : v.PeriodTruncation p r := x
        have hfw : (⟨g (f w), hg.le_one_iff_le_one.2 (f w).property⟩ : v'.integer) = f' w :=
          Subtype.ext (hf w).symm
        change map p r g hg (Ideal.Quotient.mk (v.periodIdeal p r) (f w) * xA) =
          Ideal.Quotient.mk (v'.periodIdeal p r) (f' w) * map p r g hg xA
        rw [map_mul, map_mk, hfw] }
  map_fil i _ hx := periodFiltration_le_comap_map hg i.toNat hx
  hom_phi i x hx := by
    by_cases hi : 0 ≤ i
    · simp only [periodTruncationModule, hi, ↓reduceIte]
      exact map_periodFrobenius hp0 hp1 hr hg ⟨x, hx⟩
    · simp only [periodTruncationModule, hi, ↓reduceIte]
      change map p r g hg 0 = 0
      exact map_zero _

@[simp]
theorem mapHom_apply (f : Λ →+* v.integer) (f' : Λ →+* v'.integer)
    (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
    (g : E →+* E') (hg : (v'.comap g).IsEquiv v) (hf : ∀ w : Λ, (f' w : E') = g (f w))
    (x : v.PeriodTruncation p r) :
    (mapHom hp0 hp1 hr hσ f f' hp0' hp1' g hg hf x : v'.PeriodTruncation p r) =
      map p r g hg x :=
  rfl

@[simp]
theorem mapHom_id (f : Λ →+* v.integer) (hg : (v.comap (RingHom.id E)).IsEquiv v) :
    mapHom hp0 hp1 hr hσ f f hp0 hp1 (RingHom.id E) hg (fun _ => rfl) = 𝟙 _ := by
  ext x
  exact DFunLike.congr_fun (map_id hg) x

theorem mapHom_comp (f : Λ →+* v.integer) (f' : Λ →+* v'.integer) (f'' : Λ →+* v''.integer)
    (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
    (hp0'' : (p : E'') ≠ 0) (hp1'' : v'' (p : E'') < 1)
    (g : E →+* E') (g' : E' →+* E'')
    (hg : (v'.comap g).IsEquiv v) (hg' : (v''.comap g').IsEquiv v')
    (hgg' : (v''.comap (g'.comp g)).IsEquiv v)
    (hf : ∀ w : Λ, (f' w : E') = g (f w)) (hf' : ∀ w : Λ, (f'' w : E'') = g' (f' w)) :
    mapHom hp0 hp1 hr hσ f f'' hp0'' hp1'' (g'.comp g) hgg'
        (fun w => (hf' w).trans (congrArg g' (hf w))) =
      mapHom hp0 hp1 hr hσ f f' hp0' hp1' g hg hf ≫
        mapHom hp0' hp1' hr hσ f' f'' hp0'' hp1'' g' hg' hf' := by
  ext x
  exact DFunLike.congr_fun (map_comp hg hg' hgg') x

end Functoriality

end PeriodTruncation

end Valuation

/-! ### `𝔽_p`-vector space structure on morphisms into a `p`-torsion object -/

namespace TauCeti.FilteredFrobeniusModule

section ZModModule

variable {W : Type*} [CommRing W] {σ : W →+* W} {ϖ : W}

/-- If `N` is killed by `p : ℕ`, then every morphism `M ⟶ N` is killed by `p`. -/
theorem nsmul_hom_eq_zero {p : ℕ} {M N : FilteredFrobeniusModule σ ϖ}
    (hN : ∀ y : N, p • y = 0) (f : M ⟶ N) : p • f = 0 := by
  ext x
  rw [hom_nsmul, LinearMap.smul_apply, hom_zero, LinearMap.zero_apply]
  exact hN (f x)

/-- Morphisms into a filtered Frobenius module killed by `p` form a `ZMod p`-module. -/
@[expose, instance_reducible]
noncomputable def zmodModuleHom {p : ℕ} (M N : FilteredFrobeniusModule σ ϖ)
    (hN : ∀ y : N, p • y = 0) : Module (ZMod p) (M ⟶ N) :=
  AddCommGroup.zmodModule (nsmul_hom_eq_zero hN)

/-- Postcomposition with a morphism `g : N ⟶ N'` is `ZMod p`-linear. -/
noncomputable def postcompZModLinearMap {p : ℕ} (M : FilteredFrobeniusModule σ ϖ)
    {N N' : FilteredFrobeniusModule σ ϖ} (hN : ∀ y : N, p • y = 0)
    (hN' : ∀ y : N', p • y = 0) (g : N ⟶ N') :
    @LinearMap (ZMod p) (ZMod p) _ _ (RingHom.id (ZMod p)) (M ⟶ N) (M ⟶ N') _ _
      (zmodModuleHom M N hN) (zmodModuleHom M N' hN') :=
  letI := zmodModuleHom M N hN
  letI := zmodModuleHom M N' hN'
  AddMonoidHom.toZModLinearMap p
    { toFun f := f ≫ g
      map_zero' := Limits.zero_comp
      map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _ }

/-- Precomposition with a morphism `g : M' ⟶ M` is `ZMod p`-linear. -/
noncomputable def precompZModLinearMap {p : ℕ} {M' M N : FilteredFrobeniusModule σ ϖ}
    (hN : ∀ y : N, p • y = 0) (g : M' ⟶ M) :
    @LinearMap (ZMod p) (ZMod p) _ _ (RingHom.id (ZMod p)) (M ⟶ N) (M' ⟶ N) _ _
      (zmodModuleHom M N hN) (zmodModuleHom M' N hN) :=
  letI := zmodModuleHom M N hN
  letI := zmodModuleHom M' N hN
  AddMonoidHom.toZModLinearMap p
    { toFun f := g ≫ f
      map_zero' := Limits.comp_zero
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _ }

end ZModModule

/-! ### Filtered bases and Frobenius matrices for `p`-torsion modules over `W(k)` -/

section LinearFilteredBasis

/-- A decreasing filtration `F 0 = ⊤ ≥ … ≥ F (r + 1) = ⊥` of a finite-dimensional vector
space over a field admits a finite basis `(b, weight)` adapted to the filtration: `x ∈ F i` iff
every coordinate of `x` in `b` with weight `< i` vanishes. -/
private theorem exists_submodule_filteredBasis {k M : Type*} [Field k] [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] (r : ℕ) (F : ℕ → Submodule k M) (hF0 : F 0 = ⊤)
    (hFr : F (r + 1) = ⊥) (hFant : Antitone F) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) k M) (weight : Fin d → ℕ),
      (∀ t, weight t ≤ r) ∧
      ∀ (i : ℕ) (x : M), x ∈ F i ↔ ∀ t, b.repr x t ≠ 0 → i ≤ weight t := by
  induction r generalizing M with
  | zero =>
    refine ⟨Module.finrank k M, Module.finBasis k M, fun _ => 0, fun _ => le_rfl, ?_⟩
    intro i x
    rcases i with _ | i
    · simp [hF0]
    · have hi : F (i + 1) = ⊥ := le_bot_iff.1 (hFr ▸ hFant (Nat.succ_le_succ (Nat.zero_le _)))
      simp only [hi, Submodule.mem_bot, Nat.le_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        imp_false, not_not]
      exact ⟨fun hx => by subst hx; simp, fun hx => (Module.finBasis k M).repr.injective
        (Finsupp.ext fun t => by simp [hx t])⟩
  | succ r ih =>
    let M₁ := F 1
    let G : ℕ → Submodule k M₁ := fun i => (F (i + 1)).comap M₁.subtype
    have hG0 : G 0 = ⊤ := by ext ⟨x, hx⟩; simpa [G] using hx
    have hGr : G (r + 1) = ⊥ := by
      ext ⟨x, hx⟩
      simp [G, hFr]
    have hGant : Antitone G := fun a b hab =>
      Submodule.comap_mono (hFant (Nat.add_le_add_right hab 1))
    obtain ⟨d₁, b₁, w₁, hw₁, hmem₁⟩ := ih G hG0 hGr hGant
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (F 1)
    let d₀ := Module.finrank k C
    let b₀ : Module.Basis (Fin d₀) k C := Module.finBasis k C
    let bsum : Module.Basis (Fin d₀ ⊕ Fin d₁) k (C × M₁) := b₀.prod b₁
    let e : (C × M₁) ≃ₗ[k] M := Submodule.prodEquivOfIsCompl C (F 1) hC.symm
    let b : Module.Basis (Fin (d₀ + d₁)) k M := (bsum.map e).reindex finSumFinEquiv
    let weight : Fin (d₀ + d₁) → ℕ :=
      Sum.elim (fun _ => 0) (fun t => w₁ t + 1) ∘ finSumFinEquiv.symm
    refine ⟨d₀ + d₁, b, weight, ?_, ?_⟩
    · intro t
      rcases h : finSumFinEquiv.symm t with t₀ | t₁
      · simp [weight, h]
      · simp [weight, h, hw₁ t₁]
    · intro i x
      obtain ⟨c, m, rfl⟩ : ∃ (c : C) (m : M₁), (c : M) + (m : M) = x := by
        refine ⟨(e.symm x).fst, (e.symm x).snd, ?_⟩
        simpa [e] using congrArg id (e.apply_symm_apply x)
      have hrepr₀ (t₀ : Fin d₀) :
          b.repr ((c : M) + (m : M)) (finSumFinEquiv (Sum.inl t₀)) = b₀.repr c t₀ := by
        have hcm : e (c, m) = (c : M) + (m : M) := rfl
        dsimp only [b]
        rw [← hcm, Module.Basis.repr_reindex]
        simp [bsum]
      have hrepr₁ (t₁ : Fin d₁) :
          b.repr ((c : M) + (m : M)) (finSumFinEquiv (Sum.inr t₁)) = b₁.repr m t₁ := by
        have hcm : e (c, m) = (c : M) + (m : M) := rfl
        dsimp only [b]
        rw [← hcm, Module.Basis.repr_reindex]
        simp [bsum]
      rcases i with _ | i
      · simp [hF0]
      · constructor
        · intro hx t ht
          have hc0 : c = 0 := by
            have hmem1 : (c : M) + (m : M) ∈ F 1 := hFant (Nat.le_add_left 1 i) hx
            have hc1 : (c : M) ∈ F 1 := by
              simpa using sub_mem hmem1 m.property
            exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint c.val hc1 c.property)
          have hm : m ∈ G i := by
            rw [hc0, Submodule.coe_zero, zero_add] at hx
            exact hx
          rcases h : finSumFinEquiv.symm t with t₀ | t₁
          · rw [← finSumFinEquiv.apply_symm_apply t, h, hrepr₀, hc0, map_zero] at ht
            exact (ht rfl).elim
          · rw [← finSumFinEquiv.apply_symm_apply t, h, hrepr₁] at ht
            simpa [weight, h] using Nat.succ_le_succ ((hmem₁ i m).1 hm t₁ ht)
        · intro ht
          have hc0 : c = 0 := b₀.repr.injective (Finsupp.ext fun t₀ => by
            rw [map_zero, Finsupp.zero_apply]
            by_contra hne
            have hle := ht (finSumFinEquiv (Sum.inl t₀)) (by rwa [hrepr₀])
            simp [weight] at hle)
          have hm : m ∈ G i := (hmem₁ i m).2 fun t₁ ht₁ => by
            have hle := ht (finSumFinEquiv (Sum.inr t₁)) (by rwa [hrepr₁])
            simpa [weight] using hle
          rw [hc0, Submodule.coe_zero, zero_add]
          exact hm

end LinearFilteredBasis

section WittTorsion

private theorem smul_eq_smul_of_constantCoeff_eq {p : ℕ} [Fact p.Prime] {k M : Type*} [Field k]
    [CharP k p] [PerfectRing k p] [AddCommGroup M] [Module (WittVector p k) M]
    (hpM : ∀ x : M, p • x = 0) {w₁ w₂ : WittVector p k}
    (h : WittVector.constantCoeff w₁ = WittVector.constantCoeff w₂) (x : M) :
    w₁ • x = w₂ • x := by
  have hc : w₁ - w₂ ∈ RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hc
  obtain ⟨w, hw⟩ := hc
  rw [← sub_eq_zero, ← sub_smul, hw, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hpM, smul_zero]

/-- Given a `W(k)`-module `M` killed by `p`, equip it with the induced `k`-vector space structure
through `WittVector.constantCoeff : W(k) →+* k`. -/
@[expose, instance_reducible]
noncomputable def residueModule {p : ℕ} [Fact p.Prime] (k : Type*) {M : Type*} [Field k]
    [CharP k p] [PerfectRing k p] [AddCommGroup M] [Module (WittVector p k) M]
    (hpM : ∀ x : M, p • x = 0) : Module k M where
  smul c x := (WittVector.constantCoeff_surjective p c).choose • x
  one_smul x := by
    change (WittVector.constantCoeff_surjective p (1 : k)).choose • x = x
    calc
      (WittVector.constantCoeff_surjective p (1 : k)).choose • x
          = (1 : WittVector p k) • x := smul_eq_smul_of_constantCoeff_eq hpM
              (by rw [(WittVector.constantCoeff_surjective p (1 : k)).choose_spec, map_one]) x
      _ = x := one_smul _ x
  mul_smul a b x := by
    change (WittVector.constantCoeff_surjective p (a * b)).choose • x =
      (WittVector.constantCoeff_surjective p a).choose •
        ((WittVector.constantCoeff_surjective p b).choose • x)
    rw [← mul_smul]
    exact smul_eq_smul_of_constantCoeff_eq hpM (by
      rw [(WittVector.constantCoeff_surjective p (a * b)).choose_spec, map_mul,
        (WittVector.constantCoeff_surjective p a).choose_spec,
        (WittVector.constantCoeff_surjective p b).choose_spec]) x
  smul_zero _ := smul_zero _
  smul_add _ x y := smul_add _ x y
  add_smul a b x := by
    change (WittVector.constantCoeff_surjective p (a + b)).choose • x =
      (WittVector.constantCoeff_surjective p a).choose • x +
        (WittVector.constantCoeff_surjective p b).choose • x
    rw [← add_smul]
    exact smul_eq_smul_of_constantCoeff_eq hpM (by
      rw [(WittVector.constantCoeff_surjective p (a + b)).choose_spec, map_add,
        (WittVector.constantCoeff_surjective p a).choose_spec,
        (WittVector.constantCoeff_surjective p b).choose_spec]) x
  zero_smul x := by
    change (WittVector.constantCoeff_surjective p (0 : k)).choose • x = 0
    calc
      (WittVector.constantCoeff_surjective p (0 : k)).choose • x
          = (0 : WittVector p k) • x := smul_eq_smul_of_constantCoeff_eq hpM
              (by rw [(WittVector.constantCoeff_surjective p (0 : k)).choose_spec, map_zero]) x
      _ = 0 := zero_smul _ x

theorem smul_residueModule {p : ℕ} [Fact p.Prime] (k : Type*) {M : Type*} [Field k] [CharP k p]
    [PerfectRing k p] [AddCommGroup M] [Module (WittVector p k) M] (hpM : ∀ x : M, p • x = 0)
    (w : WittVector p k) (x : M) :
    let _ := residueModule k hpM
    WittVector.constantCoeff w • x = w • x := by
  change (WittVector.constantCoeff_surjective p (WittVector.constantCoeff w)).choose • x = w • x
  exact smul_eq_smul_of_constantCoeff_eq hpM
    (WittVector.constantCoeff_surjective p (WittVector.constantCoeff w)).choose_spec x

theorem finiteDimensional_of_killed_by_p {p : ℕ} [Fact p.Prime] (k : Type*) {M : Type*} [Field k]
    [CharP k p] [PerfectRing k p] [AddCommGroup M] [Module (WittVector p k) M]
    (hpM : ∀ x : M, p • x = 0) [Module.Finite (WittVector p k) M] :
    let _ := residueModule k hpM
    FiniteDimensional k M := by
  let _ := residueModule k hpM
  obtain ⟨s, hs⟩ := ‹Module.Finite (WittVector p k) M›.fg_top
  refine ⟨⟨s, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  have hx : x ∈ Submodule.span (WittVector p k) (s : Set M) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul w y _ hy =>
    rw [← smul_residueModule k hpM w y]
    exact Submodule.smul_mem _ _ hy

/-- A filtered `k`-basis of a `p`-torsion filtered Frobenius module `M` over `W(k)` supported in
`[0, r]`: a `k`-basis `(basis t)` of `M` equipped with weights `weight t ≤ r` such that
`x ∈ M.fil i` iff every nonzero coordinate of `x` has weight at least `i`. -/
structure FilteredBasis {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (M : FilteredFrobeniusModule (WittVector.frobenius : WittVector p k →+* WittVector p k)
      (p : WittVector p k))
    (hpM : ∀ x : M, p • x = 0) (r : ℕ) where
  /-- The dimension `dim_k M`. -/
  dim : ℕ
  /-- The underlying `k`-basis of `M` (for the residue `k`-vector space structure). -/
  basis : @Module.Basis (Fin dim) k M _ _ (residueModule k hpM)
  /-- The filtration jump weight `i_t` of each basis vector `e_t`. -/
  weight : Fin dim → ℕ
  /-- All weights lie in `[0, r]`. -/
  weight_le : ∀ t, weight t ≤ r
  /-- An element lies in `Fil^i M` iff all of its nonzero basis coordinates have weight `≥ i`. -/
  mem_fil_iff : ∀ (i : ℕ) (x : M), x ∈ M.fil i ↔
    ∀ t, (@Module.Basis.repr (Fin dim) k M _ _ (residueModule k hpM) basis x) t ≠ 0 →
      i ≤ weight t

namespace FilteredBasis

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {M : FilteredFrobeniusModule (WittVector.frobenius : WittVector p k →+* WittVector p k)
    (p : WittVector p k)}
  {hpM : ∀ x : M, p • x = 0} {r : ℕ} (b : FilteredBasis M hpM r)

/-- Each basis vector `e_t` lies in `Fil^(weight t) M`. -/
theorem basis_mem_fil (t : Fin b.dim) : b.basis t ∈ M.fil (b.weight t) := by
  let _ := residueModule k hpM
  exact (b.mem_fil_iff (b.weight t) (b.basis t)).2 fun s hs => by
    have : s = t := by
      by_contra hne
      simp [b.basis.repr_self, hne] at hs
    subst this
    exact le_rfl

/-- `e_t ∈ Fil^i M` whenever `i ≤ weight t`. -/
theorem basis_mem_fil_of_le {i : ℕ} {t : Fin b.dim} (hi : i ≤ b.weight t) :
    b.basis t ∈ M.fil i :=
  M.fil_antitone (Int.ofNat_le.2 hi) (b.basis_mem_fil t)

/-- The `k`-Frobenius matrix `(λ_{st})` attached to a filtered basis: its `t`-th column records
`φ^(weight t)(e_t) = ∑_s λ_{st} • e_s`. -/
noncomputable def frobMatrix : Matrix (Fin b.dim) (Fin b.dim) k :=
  letI := residueModule k hpM
  fun s t => b.basis.repr (M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩) s

/-- Column expansion: `φ^(weight t)(e_t) = ∑_s λ_{st} • e_s`. -/
theorem phi_basis_eq (t : Fin b.dim) :
    let _ := residueModule k hpM
    M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩ =
      ∑ s, b.frobMatrix s t • b.basis s := by
  let _ := residueModule k hpM
  exact (b.basis.sum_repr _).symm

omit [CharP k p] [PerfectRing k p] in
/-- On a `p`-torsion object, `φ^i` vanishes on `Fil^(i+1) M`. -/
theorem phi_eq_zero_of_mem_succ (hpM : ∀ x : M, p • x = 0) {i : ℤ} {x : M}
    (hxi : x ∈ M.fil i) (hx1 : x ∈ M.fil (i + 1)) : M.phi i ⟨x, hxi⟩ = 0 := by
  rw [M.phi_congr rfl hxi (M.fil_antitone (lt_add_one i).le hx1), M.phi_succ i x hx1,
    Nat.cast_smul_eq_nsmul]
  exact hpM _

/-- When `M` is generating, the family `(φ^(weight t)(e_t))_{t}` spans `M` over `k`. -/
theorem span_phi_basis_eq_top (hsupp : M.IsSupportedIn 0 r) (hgen : M.IsGenerating) :
    let _ := residueModule k hpM
    Submodule.span k
      (Set.range fun t => M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩) = ⊤ := by
  let _ := residueModule k hpM
  set S : Submodule k M :=
    Submodule.span k (Set.range fun t => M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩)
  have him : ∀ (i : ℕ) (x : M) (hx : x ∈ M.fil i), M.phi i ⟨x, hx⟩ ∈ S := by
    intro i x hx
    have hsum : x = ∑ t, b.basis.repr x t • b.basis t := (b.basis.sum_repr x).symm
    let v : Fin b.dim → M.fil i := fun t =>
      if h : i ≤ b.weight t then
        ⟨b.basis.repr x t • b.basis t, by
          obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (b.basis.repr x t)
          rw [← hw, smul_residueModule]
          exact Submodule.smul_mem _ _ (b.basis_mem_fil_of_le h)⟩
      else 0
    have hxsum : (⟨x, hx⟩ : M.fil i) = ∑ t, v t := by
      ext1
      rw [Submodule.coe_sum]
      refine hsum.trans (Finset.sum_congr rfl fun t _ => ?_)
      by_cases h : i ≤ b.weight t
      · simp [v, h]
      · have ht0 : b.basis.repr x t = 0 := by
          by_contra hne
          exact h ((b.mem_fil_iff i x).1 hx t hne)
        simp [v, h, ht0]
    have hsplit : M.phi i ⟨x, hx⟩ =
        ∑ t : Fin b.dim, if h : i ≤ b.weight t then
          (b.basis.repr x t ^ p) • M.phi i ⟨b.basis t, b.basis_mem_fil_of_le h⟩ else 0 := by
      rw [hxsum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : i ≤ b.weight t
      · have hlift := WittVector.constantCoeff_surjective p (b.basis.repr x t)
        have hv : v t = hlift.choose • ⟨b.basis t, b.basis_mem_fil_of_le h⟩ := by
          ext1
          change _ = hlift.choose • b.basis t
          rw [← smul_residueModule k hpM hlift.choose (b.basis t), hlift.choose_spec]
          simp [v, h]
        rw [hv, (M.phi i).map_smulₛₗ]
        simp only [h, ↓reduceDIte]
        change WittVector.frobenius hlift.choose • _ = _
        rw [← smul_residueModule k hpM, WittVector.constantCoeff_apply,
          WittVector.coeff_frobenius_charP, ← WittVector.constantCoeff_apply, hlift.choose_spec]
      · have hv0 : v t = 0 := by simp [v, h]
        rw [hv0, map_zero]
        simp [h]
    rw [hsplit]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases h : i ≤ b.weight t
    · simp only [h, ↓reduceDIte]
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      · have hi0 : M.phi i ⟨b.basis t, b.basis_mem_fil_of_le h⟩ = 0 :=
          phi_eq_zero_of_mem_succ hpM _ (b.basis_mem_fil_of_le hlt)
        rw [hi0, smul_zero]
        exact zero_mem _
    · simp [h]
  let S_W : Submodule (WittVector p k) M :=
    { toAddSubmonoid := S.toAddSubmonoid
      smul_mem' w y hy := by
        rw [← smul_residueModule k hpM w y]
        exact S.smul_mem _ hy }
  refine top_le_iff.1 fun z _ => ?_
  have hz : z ∈ (⊤ : Submodule (WittVector p k) M) := Submodule.mem_top
  rw [← (isGenerating_iff_of_isSupportedIn hsupp).1 hgen] at hz
  have hle : (⨆ i ∈ Set.Icc (0 : ℤ) r,
      Submodule.span (WittVector p k) (Set.range (M.phi i))) ≤ S_W := by
    refine iSup₂_le fun i hi => Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) :=
      ⟨i.toNat, (Int.toNat_of_nonneg (Set.mem_Icc.1 hi).1).symm⟩
    exact him n x hx
  exact hle hz

/-- When `M` is generating, the Frobenius matrix `b.frobMatrix` has unit determinant over `k`. -/
theorem isUnit_det_frobMatrix (hsupp : M.IsSupportedIn 0 r) (hgen : M.IsGenerating) :
    IsUnit b.frobMatrix.det := by
  let _ := residueModule k hpM
  let _ : FiniteDimensional k M := Module.Finite.of_basis b.basis
  let b' : Module.Basis (Fin b.dim) k M :=
    basisOfTopLeSpanOfCardEqFinrank
      (fun t => M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩)
      (b.span_phi_basis_eq_top hsupp hgen).ge
      (by simp [Module.finrank_eq_card_basis b.basis])
  have hmat : b.basis.toMatrix b' = b.frobMatrix := by
    ext s t
    change b.basis.repr (b' t) s = _
    simp [b', frobMatrix]
  have hmul : b.frobMatrix * b'.toMatrix b.basis = 1 := by
    rw [← hmat]
    exact Module.Basis.toMatrix_mul_toMatrix_flip b.basis b'
  exact isUnit_iff_exists_inv.2 ⟨(b'.toMatrix b.basis).det, by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

end FilteredBasis

/-- Every `p`-torsion finite `W(k)`-module `M` in `FilteredFrobeniusModule` supported in `[0, r]`
admits a filtered `k`-basis. -/
theorem exists_filteredBasis {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p]
    (M : FilteredFrobeniusModule (WittVector.frobenius : WittVector p k →+* WittVector p k)
      (p : WittVector p k))
    (hpM : ∀ x : M, p • x = 0) (r : ℕ) (hsupp : M.IsSupportedIn 0 r)
    [Module.Finite (WittVector p k) M] : Nonempty (FilteredBasis M hpM r) := by
  let _ := residueModule k hpM
  let _ : FiniteDimensional k M := finiteDimensional_of_killed_by_p k hpM
  let F : ℕ → Submodule k M := fun i =>
    { toAddSubmonoid := (M.fil i).toAddSubmonoid
      smul_mem' c x hx := by
        obtain ⟨w, rfl⟩ := WittVector.constantCoeff_surjective p c
        rw [smul_residueModule]
        exact Submodule.smul_mem _ _ hx }
  have hF0 : F 0 = ⊤ := by ext x; simp [F, hsupp.fil_eq_top le_rfl]
  have hFr : F (r + 1) = ⊥ := by ext x; simp [F, hsupp.fil_eq_bot (lt_add_one _)]
  have hFant : Antitone F := fun _ _ hab => M.fil_antitone (Int.ofNat_le.2 hab)
  obtain ⟨d, b, weight, hw, hmem⟩ := exists_submodule_filteredBasis r F hF0 hFr hFant
  exact ⟨⟨d, b, weight, hw, fun i x => hmem i x⟩⟩

end WittTorsion

end TauCeti.FilteredFrobeniusModule
