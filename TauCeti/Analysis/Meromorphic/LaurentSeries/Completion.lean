/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import TauCeti.RingTheory.LaurentSeries.CompleteFiltration
public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Completing meromorphic germs with a fixed order bound

Complete the space of germs of order at least `b` using the successive order windows.
Laurent expansion identifies the limit with all formal Laurent series of order at least
`b`. Every finite family of formal Laurent series comes from completed jets for one
common lower bound.
The comparison carries dilation to formal rescaling and tests invertibility
on arbitrary representatives of the finite jets.

For the analytic and formal coefficient fields see Ramis, Sauloy
and Zhang, *Local analytic classification of q-difference equations*, §2.1.1.
-/

public noncomputable section

open scoped LaurentSeries
open HahnSeries TauCeti.ModuleTower

namespace TauCeti.meromorphicGerms

variable {K : Type*} [NontriviallyNormedField K] (a : K) (b : ℤ)

/-- The subspace discarded by a jet of length `n` starting at order `b`. -/
def jetFiltration (n : ℕ) : Submodule K (orderGE a b) :=
  (orderGE a (b + n)).comap (orderGE a b).subtype

theorem jetFiltration_antitone : Antitone (jetFiltration a b) :=
  fun _ _ h ↦ Submodule.comap_mono (orderGE_antitone a (by omega))

@[simp]
theorem jetFiltration_zero : jetFiltration a b 0 = ⊤ := by
  simp [jetFiltration]

/-- The transition tower of order windows from `b` to `b + n`. -/
abbrev jetTower := quotients (jetFiltration a b) (jetFiltration_antitone a b)

@[simp]
theorem mem_jetFiltration_iff (n : ℕ) (x : orderGE a b) :
    x ∈ jetFiltration a b n ↔ x.val ∈ orderGE a (b + n) := Iff.rfl

theorem mem_jetFiltration_iff_coeff (n : ℕ) (x : orderGE a b) :
    x ∈ jetFiltration a b n ↔ ∀ k : ℤ, k < b + n → (laurentSeries a x.val).coeff k = 0 := by
  rw [mem_jetFiltration_iff, mem_orderGE_iff_coeff]

variable {a b}

@[simp]
theorem laurentSeries_mem_lattice_iff (x : meromorphicGerms K a) :
    laurentSeries a x ∈ LaurentSeries.lattice K K b ↔ x ∈ orderGE a b := by
  rw [LaurentSeries.mem_lattice_iff_le_orderTop, orderTop_laurentSeries, mem_orderGE]

/-- Expansion of germs restricted to a fixed order bound. -/
def laurentSeriesOrderGE (a : K) (b : ℤ) : orderGE a b →ₗ[K] LaurentSeries.lattice K K b where
  toFun x := ⟨laurentSeries a x.val, (laurentSeries_mem_lattice_iff x.val).mpr x.property⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    ext k
    simp [coeff_laurentSeries_smul]

@[simp]
theorem laurentSeriesOrderGE_apply (x : orderGE a b) :
    (laurentSeriesOrderGE a b x).val = laurentSeries a x.val := by rfl

/-- Expansion followed by reduction to the formal coefficient window. -/
def toLatticeQuotient (a : K) (b : ℤ) (n : ℕ) :
    orderGE a b →ₗ[K] LaurentSeries.latticeQuotient K K b (b + n) :=
  Submodule.mkQ _ ∘ₗ laurentSeriesOrderGE a b

@[simp]
theorem toLatticeQuotient_apply (n : ℕ) (x : orderGE a b) :
    toLatticeQuotient a b n x = Submodule.Quotient.mk (laurentSeriesOrderGE a b x) := by rfl

theorem ker_toLatticeQuotient (n : ℕ) :
    LinearMap.ker (toLatticeQuotient a b n) = jetFiltration a b n := by
  ext x
  rw [LinearMap.mem_ker, toLatticeQuotient_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply, laurentSeriesOrderGE_apply,
    laurentSeries_mem_lattice_iff, mem_jetFiltration_iff]

/-- A finite Laurent polynomial gives a germ representing any prescribed window. -/
theorem toLatticeQuotient_surjective (n : ℕ) :
    Function.Surjective (toLatticeQuotient a b n) := by
  intro z
  let e := LaurentSeries.latticeQuotientEquiv K K b (b + n)
  let m (i : Finset.Ico b (b + n)) : orderGE a b :=
    ⟨(monomial a i (e z i)).val, orderGE_antitone a (Finset.mem_Ico.mp i.property).1
      (monomial a i (e z i)).property⟩
  refine ⟨∑ i, m i, e.injective ?_⟩
  funext k
  rw [toLatticeQuotient_apply, LaurentSeries.latticeQuotientEquiv_mk,
    laurentSeriesOrderGE_apply, Submodule.coe_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single k]
  · simp [m, coe_monomial, laurentSeries_smul_coordinate_zpow]
  · intro j _ hj
    simp [m, coe_monomial, laurentSeries_smul_coordinate_zpow,
      coeff_single_of_ne (show (k : ℤ) ≠ j from fun h ↦ hj (Subtype.ext h.symm))]
  · simp

/-- At every precision, analytic and formal jets of the same order bound are isomorphic. -/
def jetLaurentQuotientEquiv (a : K) (b : ℤ) (n : ℕ) :
    (jetTower a b).obj (Opposite.op n) ≃ₗ[K] LaurentSeries.latticeQuotient K K b (b + n) :=
  quotientsLiftEquiv _ (jetFiltration_antitone a b) n (toLatticeQuotient a b n)
    (ker_toLatticeQuotient n) (toLatticeQuotient_surjective n)

@[simp]
theorem jetLaurentQuotientEquiv_quotientsπ (n : ℕ) (s : orderGE a b) :
    jetLaurentQuotientEquiv a b n (quotientsπ _ (jetFiltration_antitone a b) n s) =
      toLatticeQuotient a b n s := by
  rw [jetLaurentQuotientEquiv, quotientsLiftEquiv_quotientsπ]

@[simp]
theorem jetLaurentQuotientEquiv_symm_mk_laurentSeriesOrderGE (n : ℕ) (s : orderGE a b) :
    (jetLaurentQuotientEquiv a b n).symm (Submodule.Quotient.mk (laurentSeriesOrderGE a b s)) =
      quotientsπ _ (jetFiltration_antitone a b) n s := by
  apply (jetLaurentQuotientEquiv a b n).injective
  rw [LinearEquiv.apply_symm_apply, jetLaurentQuotientEquiv_quotientsπ, toLatticeQuotient_apply]

/-- A single term lifts to the corresponding meromorphic monomial. This also applies
above the window, where the resulting class vanishes. -/
@[simp]
theorem jetLaurentQuotientEquiv_symm_mk_single (n : ℕ) {k : ℤ} (hk : b ≤ k) (c : K) :
    (jetLaurentQuotientEquiv a b n).symm
      (Submodule.Quotient.mk ⟨single k c, LaurentSeries.single_mem_lattice hk c⟩) =
      quotientsπ _ (jetFiltration_antitone a b) n
        ⟨(monomial a k c).val, orderGE_antitone a hk (monomial a k c).property⟩ := by
  apply (jetLaurentQuotientEquiv a b n).injective
  rw [LinearEquiv.apply_symm_apply, jetLaurentQuotientEquiv_quotientsπ, toLatticeQuotient_apply]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  rw [laurentSeriesOrderGE_apply, coe_monomial, laurentSeries_smul_coordinate_zpow]

/-- Reducing a germ jet to lower precision agrees with reducing its formal expansion. -/
@[simp]
theorem jetLaurentQuotientEquiv_transitionOfLE {n m : ℕ} (h : n ≤ m)
    (x : (jetTower a b).obj (Opposite.op m)) :
    jetLaurentQuotientEquiv a b n ((jetTower a b).transitionOfLE h x) =
      Submodule.factor (Submodule.comap_mono (LaurentSeries.lattice_antitone
        (show b + (n : ℤ) ≤ b + m by omega))) (jetLaurentQuotientEquiv a b m x) := by
  obtain ⟨s, rfl⟩ := quotientsπ_surjective _ (jetFiltration_antitone a b) m x
  rw [transitionOfLE_quotientsπ, jetLaurentQuotientEquiv_quotientsπ,
    jetLaurentQuotientEquiv_quotientsπ]
  simp only [toLatticeQuotient_apply]
  exact (Submodule.factor_mk _ _).symm

open CategoryTheory Opposite
open TauCeti.LaurentSeries (isCompleteFiltration_lattice_comap)

/-- The finite analytic and formal comparisons give an isomorphism of towers. -/
def jetLaurentTowerIso (a : K) (b : ℤ) :
    jetTower a b ≅ quotients _ (isCompleteFiltration_lattice_comap K K b).antitone :=
  NatIso.ofComponents (fun n ↦ ((jetLaurentQuotientEquiv a b n.unop).trans
    (quotientsObjEquiv _
      (isCompleteFiltration_lattice_comap K K b).antitone n.unop).symm).toModuleIso) (by
    rintro ⟨m⟩ ⟨n⟩ f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      map_hom_eq_transitionOfLE _ f, map_hom_eq_transitionOfLE _ f]
    simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, unop_op]
    rw [jetLaurentQuotientEquiv_transitionOfLE, transitionOfLE_quotientsObjEquiv_symm])

@[simp]
theorem jetLaurentTowerIso_hom_app (n : ℕ) (x : (jetTower a b).obj (op n)) :
    ((jetLaurentTowerIso a b).hom.app (op n)).hom x =
      (quotientsObjEquiv _ (isCompleteFiltration_lattice_comap K K b).antitone n).symm
        (jetLaurentQuotientEquiv a b n x) := by
  simp only [jetLaurentTowerIso, NatIso.ofComponents_hom_app,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, unop_op]

@[simp]
theorem jetLaurentTowerIso_inv_app (n : ℕ)
    (y : (quotients _ (isCompleteFiltration_lattice_comap K K b).antitone).obj (op n)) :
    ((jetLaurentTowerIso a b).inv.app (op n)).hom y =
      (jetLaurentQuotientEquiv a b n).symm
        (quotientsObjEquiv _ (isCompleteFiltration_lattice_comap K K b).antitone n y) := by
  simp only [jetLaurentTowerIso, NatIso.ofComponents_inv_app,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, unop_op]

/-- Passage to the limit identifies completed germs with the formal Laurent lattice. -/
def jetLaurentEquiv (a : K) (b : ℤ) :
    (jetTower a b).lim ≃ₗ[K] LaurentSeries.lattice K K b :=
  (limEquivOfIso (jetLaurentTowerIso a b)).trans
    (LinearEquiv.ofBijective _
      (isCompleteFiltration_lattice_comap K K b).toLimQuotients_bijective).symm

/-- The finite comparison is reduction of the completed comparison. -/
@[simp↓]
theorem jetLaurentQuotientEquiv_limπ (n : ℕ) (x : (jetTower a b).lim) :
    jetLaurentQuotientEquiv a b n ((jetTower a b).limπ n x) =
      Submodule.Quotient.mk (jetLaurentEquiv a b x) := by
  let e := LinearEquiv.ofBijective _
    (isCompleteFiltration_lattice_comap K K b).toLimQuotients_bijective
  have he : toLimQuotients _ (isCompleteFiltration_lattice_comap K K b).antitone
      (jetLaurentEquiv a b x) =
      limMap (jetLaurentTowerIso a b).hom x := by
    rw [jetLaurentEquiv, LinearEquiv.trans_apply, limEquivOfIso_apply]
    exact e.apply_symm_apply (limMap (jetLaurentTowerIso a b).hom x)
  let hF := (isCompleteFiltration_lattice_comap K K b).antitone
  have h := congrArg (fun y ↦ (quotients _ hF).limπ n y) he
  rw [← LinearMap.comp_apply, limπ_comp_toLimQuotients,
    ← LinearMap.comp_apply _ (limMap _), limπ_comp_limMap, LinearMap.comp_apply] at h
  apply (quotientsObjEquiv _ hF n).symm.injective
  rw [quotientsObjEquiv_symm_mk]
  rw [jetLaurentTowerIso_hom_app] at h
  exact h.symm

@[simp↓]
theorem limπ_jetLaurentEquiv_symm (n : ℕ) (f : LaurentSeries.lattice K K b) :
    (jetTower a b).limπ n ((jetLaurentEquiv a b).symm f) =
      (jetLaurentQuotientEquiv a b n).symm (Submodule.Quotient.mk f) := by
  apply (jetLaurentQuotientEquiv a b n).injective
  rw [jetLaurentQuotientEquiv_limπ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Laurent expansion on the inverse limit of finite jets. -/
def jetLaurentSeries (a : K) (b : ℤ) : (jetTower a b).lim →ₗ[K] K⸨X⸩ :=
  (LaurentSeries.lattice K K b).subtype ∘ₗ (jetLaurentEquiv a b).toLinearMap

theorem jetLaurentSeries_injective : Function.Injective (jetLaurentSeries a b) :=
  Subtype.val_injective.comp (jetLaurentEquiv a b).injective

@[simp]
theorem jetLaurentSeries_inj {x y : (jetTower a b).lim} :
    jetLaurentSeries a b x = jetLaurentSeries a b y ↔ x = y :=
  jetLaurentSeries_injective.eq_iff

@[simp]
theorem jetLaurentEquiv_apply (x : (jetTower a b).lim) :
    (jetLaurentEquiv a b x).val = jetLaurentSeries a b x := by rfl

theorem le_orderTop_jetLaurentSeries (x : (jetTower a b).lim) :
    (b : WithTop ℤ) ≤ (jetLaurentSeries a b x).orderTop :=
  LaurentSeries.mem_lattice_iff_le_orderTop.mp (jetLaurentEquiv a b x).property

/-- A representative of the jet of length `n` computes all coefficients below `b + n`. -/
theorem coeff_jetLaurentSeries_of_rep {x : (jetTower a b).lim} {n : ℕ} {y : orderGE a b}
    (hy : quotientsπ _ (jetFiltration_antitone a b) n y = (jetTower a b).limπ n x)
    {k : ℤ} (hk : k < b + n) :
    (jetLaurentSeries a b x).coeff k = (laurentSeries a y.val).coeff k := by
  have he := jetLaurentQuotientEquiv_limπ n x
  rw [← hy, jetLaurentQuotientEquiv_quotientsπ, toLatticeQuotient_apply,
    Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.coe_sub, jetLaurentEquiv_apply, laurentSeriesOrderGE_apply,
    LaurentSeries.mem_lattice_iff] at he
  have h := he k hk
  rw [coeff_sub, sub_eq_zero] at h
  exact h.symm

/-- Completed expansion on the jets of a germ is its Laurent expansion. -/
@[simp]
theorem jetLaurentSeries_toLimQuotients (y : orderGE a b) :
    jetLaurentSeries a b (toLimQuotients _ (jetFiltration_antitone a b) y) =
      laurentSeries a y.val := by
  ext k
  exact coeff_jetLaurentSeries_of_rep (n := (k - b + 1).toNat)
    (by rw [limπ_apply, coe_toLimQuotients_apply]) (by omega)

@[simp]
theorem jetLaurentEquiv_toLimQuotients (y : orderGE a b) :
    jetLaurentEquiv a b (toLimQuotients _ (jetFiltration_antitone a b) y) =
      laurentSeriesOrderGE a b y :=
  Subtype.ext (jetLaurentSeries_toLimQuotients y)

@[simp]
theorem jetLaurentSeries_jetLaurentEquiv_symm (f : LaurentSeries.lattice K K b) :
    jetLaurentSeries a b ((jetLaurentEquiv a b).symm f) = f.val := by
  rw [← jetLaurentEquiv_apply, LinearEquiv.apply_symm_apply]

/-- After allowing all lower bounds, every finite family of formal Laurent series
comes from one common completed order lattice. -/
theorem exists_forall_jetLaurentSeries_eq {ι : Type*} [Finite ι] (a : K) (f : ι → K⸨X⸩) :
    ∃ (b : ℤ) (x : ι → (jetTower a b).lim), ∀ i, jetLaurentSeries a b (x i) = f i := by
  obtain ⟨b, hb⟩ := LaurentSeries.exists_forall_mem_lattice K f
  refine ⟨b, fun i ↦ (jetLaurentEquiv a b).symm ⟨f i, hb i⟩, fun i ↦ ?_⟩
  rw [jetLaurentSeries_jetLaurentEquiv_symm]

variable (q : Kˣ) (b : ℤ)

theorem jetFiltration_le_comap_rescaleOrderGE (n : ℕ) :
    jetFiltration (0 : K) b n ≤ (jetFiltration 0 b n).comap (rescaleOrderGE q b) := by
  intro x hx
  simpa only [Submodule.mem_comap, mem_jetFiltration_iff,
    rescaleOrderGE_apply, mem_orderGE, order_rescale] using hx

/-- Dilation induced by the compatible maps of finite jets. -/
def rescaleJets : Module.End K (jetTower (0 : K) b).lim :=
  limQuotientsMap (τ := RingHom.id K) (jetFiltration_antitone (0 : K) b)
    (jetFiltration_antitone (0 : K) b)
    (rescaleOrderGE q b) (fun n ↦ ⟨n, jetFiltration_le_comap_rescaleOrderGE q b n⟩)

@[simp]
theorem rescaleJets_toLimQuotients (y : orderGE (0 : K) b) :
    rescaleJets q b (toLimQuotients _ (jetFiltration_antitone (0 : K) b) y) =
      toLimQuotients _ (jetFiltration_antitone (0 : K) b) (rescaleOrderGE q b y) := by
  rw [rescaleJets, limQuotientsMap_toLimQuotients]

variable {b} {c : ℤ} {n : ℕ}

/-- Rescaling a representative computes the rescaled jet at the same precision. -/
theorem limπ_rescaleJets_of_rep {x : (jetTower (0 : K) b).lim} {y : orderGE (0 : K) b}
    (hy : quotientsπ _ (jetFiltration_antitone (0 : K) b) n y = (jetTower (0 : K) b).limπ n x) :
    (jetTower (0 : K) b).limπ n (rescaleJets q b x) =
      quotientsπ _ (jetFiltration_antitone (0 : K) b) n (rescaleOrderGE q b y) := by
  rw [rescaleJets]
  exact limπ_limQuotientsMap (jetFiltration_antitone (0 : K) b)
    (jetFiltration_antitone (0 : K) b) (rescaleOrderGE q b) _
    (jetFiltration_le_comap_rescaleOrderGE q b n) hy

variable (b) in
/-- Laurent expansion carries dilation of completed jets to formal rescaling. -/
@[simp]
theorem jetLaurentSeries_rescaleJets (x : (jetTower (0 : K) b).lim) :
    jetLaurentSeries 0 b (rescaleJets q b x) =
      LaurentSeries.rescale q (jetLaurentSeries 0 b x) := by
  ext k
  let m := (k - b + 1).toNat
  obtain ⟨y, hy⟩ := quotientsπ_surjective _ (jetFiltration_antitone (0 : K) b) m
    ((jetTower (0 : K) b).limπ m x)
  have hk : k < b + m := by omega
  rw [coeff_jetLaurentSeries_of_rep (limπ_rescaleJets_of_rep q hy).symm hk,
    rescaleOrderGE_apply, laurentSeries_rescale, LaurentSeries.coeff_rescale,
    LaurentSeries.coeff_rescale, coeff_jetLaurentSeries_of_rep hy hk]

@[simp]
theorem rescaleJets_one (b : ℤ) : rescaleJets (1 : Kˣ) b = 1 := by
  apply LinearMap.ext
  intro x
  apply jetLaurentSeries_injective
  rw [jetLaurentSeries_rescaleJets, map_one]
  rfl

theorem rescaleJets_mul (r : Kˣ) (b : ℤ) :
    rescaleJets (q * r) b = rescaleJets q b * rescaleJets r b := by
  apply LinearMap.ext
  intro x
  apply jetLaurentSeries_injective
  rw [mul_apply_eq_comp, jetLaurentSeries_rescaleJets, jetLaurentSeries_rescaleJets,
    jetLaurentSeries_rescaleJets, map_mul]
  rfl

/-- Length-`n` representatives determine the Laurent coefficients of the product of the two
expansions in every degree strictly below `b + c + n`. -/
theorem coeff_jetLaurentSeries_mul_of_rep {x : (jetTower a b).lim} {y : (jetTower a c).lim}
    {s : orderGE a b} {t : orderGE a c}
    (hs : quotientsπ _ (jetFiltration_antitone a b) n s = (jetTower a b).limπ n x)
    (ht : quotientsπ _ (jetFiltration_antitone a c) n t = (jetTower a c).limπ n y)
    {k : ℤ} (hk : k < b + c + n) :
    (jetLaurentSeries a b x * jetLaurentSeries a c y).coeff k =
      (laurentSeries a (s.val * t.val)).coeff k := by
  rw [LaurentSeries.coeff_mul_eq_sum (le_orderTop_jetLaurentSeries x)
    (le_orderTop_jetLaurentSeries y),
    coeff_laurentSeries_mul_eq_sum ((mem_orderGE _ b).mp s.property)
      ((mem_orderGE _ c).mp t.property)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  rw [coeff_jetLaurentSeries_of_rep hs (by omega : i < b + n),
    coeff_jetLaurentSeries_of_rep ht (by omega : k - i < c + n)]

variable {ι κ δ : Type*}

/-- Entrywise length-`n` representatives determine the Laurent coefficients of every entry
of the matrix product in degrees strictly below `b + c + n`. -/
theorem coeff_jetLaurentSeries_matrix_mul_of_rep [Fintype κ]
    {X : Matrix ι κ (jetTower a b).lim} {Y : Matrix κ δ (jetTower a c).lim}
    {S : Matrix ι κ (orderGE a b)} {T : Matrix κ δ (orderGE a c)}
    (hs : ∀ i j, quotientsπ _ (jetFiltration_antitone a b) n (S i j) =
      (jetTower a b).limπ n (X i j))
    (ht : ∀ i j, quotientsπ _ (jetFiltration_antitone a c) n (T i j) =
      (jetTower a c).limπ n (Y i j))
    {k : ℤ} (hk : k < b + c + n) (i : ι) (j : δ) :
    ((X.map (jetLaurentSeries a b) * Y.map (jetLaurentSeries a c)) i j).coeff k =
      (laurentSeries a ((S.map Subtype.val * T.map Subtype.val) i j)).coeff k := by
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun r _ ↦ coeff_jetLaurentSeries_mul_of_rep (hs i r) (ht r j) hk

/-- An entrywise representative of a matrix at precision `n`. -/
abbrev RepresentsJet (n : ℕ) (S : Matrix ι κ (orderGE a b)) (X : Matrix ι κ (jetTower a b).lim) :
    Prop := ∀ i j, quotientsπ _ (jetFiltration_antitone a b) n (S i j) =
      (jetTower a b).limπ n (X i j)

theorem exists_representsJet (n : ℕ) (X : Matrix ι κ (jetTower a b).lim) :
    ∃ S, RepresentsJet n S X := by
  choose s hs using fun i j ↦ quotientsπ_surjective _ (jetFiltration_antitone a b) n
    ((jetTower a b).limπ n (X i j))
  exact ⟨Matrix.of s, hs⟩

theorem RepresentsJet.rescale {S : Matrix ι κ (orderGE (0 : K) b)}
    {X : Matrix ι κ (jetTower (0 : K) b).lim} (hs : RepresentsJet n S X) :
    RepresentsJet n (S.map (rescaleOrderGE q b)) (X.map (rescaleJets q b)) :=
  fun i j ↦ (limπ_rescaleJets_of_rep q (hs i j)).symm

/-- Two formal matrices agree exactly when their residual germ matrices vanish to the
required order at every precision. The residuals need only detect coefficient equality
below the current cutoff. -/
theorem eq_iff_forall_residual_mem_orderGE (d : ℤ) (X Y : Matrix ι κ K⸨X⸩)
    {W : Type*} (P : ℕ → W → Prop) (D : W → Matrix ι κ (meromorphicGerms K a))
    (hex : ∀ n, ∃ r, P n r)
    (hcoeff : ∀ n r, P n r → ∀ i j k, k < d + (n : ℤ) →
      ((X i j).coeff k = (Y i j).coeff k ↔ (laurentSeries a (D r i j)).coeff k = 0)) :
    X = Y ↔ ∀ n r, P n r → ∀ i j, D r i j ∈ orderGE a (d + n) := by
  constructor
  · intro eq n r hr i j
    rw [mem_orderGE_iff_coeff]
    exact fun k hk ↦ (hcoeff n r hr i j k hk).mp (by rw [eq])
  · intro h
    ext i j k
    let n := (k - d + 1).toNat
    obtain ⟨r, hr⟩ := hex n
    have hk : k < d + n := by omega
    exact (hcoeff n r hr i j k hk).mpr
      ((mem_orderGE_iff_coeff _ _ _).mp (h n r hr i j) k hk)

variable [Fintype κ]

/-- For a possibly rectangular formal matrix `G`, the matrix `H` is a right inverse exactly
when `S * T - 1` has order at least `b + c + n` for all length-`n` representatives. -/
theorem map_jetLaurentSeries_mul_eq_one_iff [DecidableEq ι]
    (G : Matrix ι κ (jetTower a b).lim) (H : Matrix κ ι (jetTower a c).lim) :
    G.map (jetLaurentSeries a b) * H.map (jetLaurentSeries a c) = 1 ↔
      ∀ (n : ℕ) S T, RepresentsJet n S G → RepresentsJet n T H →
        ∀ i j, (S.map Subtype.val * T.map Subtype.val -
          (1 : Matrix ι ι (meromorphicGerms K a))) i j ∈ orderGE a (b + c + n) := by
  rw [eq_iff_forall_residual_mem_orderGE (b + c) _ _
    (fun n (p : Matrix ι κ (orderGE a b) × Matrix κ ι (orderGE a c)) ↦
      RepresentsJet n p.1 G ∧ RepresentsJet n p.2 H)
    (fun p ↦ p.1.map Subtype.val * p.2.map Subtype.val - 1)
    (by
      intro n
      obtain ⟨S, hs⟩ := exists_representsJet n G
      obtain ⟨T, ht⟩ := exists_representsJet n H
      exact ⟨(S, T), hs, ht⟩)
    (by
      rintro n ⟨S, T⟩ ⟨hs, ht⟩ i j k hk
      rw [coeff_jetLaurentSeries_matrix_mul_of_rep hs ht hk, Matrix.sub_apply,
        map_sub, coeff_sub, sub_eq_zero, Matrix.one_apply, Matrix.one_apply]
      split <;> simp)]
  simp only [Prod.forall, and_imp]

variable [Fintype ι]

/-- Invertibility after formal localization is equivalent to the existence of compatible
inverse jets with a single order bound independent of precision. -/
theorem isUnit_map_jetLaurentSeries_iff [DecidableEq ι] (G : Matrix ι ι (jetTower a b).lim) :
    IsUnit (G.map (jetLaurentSeries a b)) ↔
      ∃ (d : ℤ) (H : Matrix ι ι (jetTower a d).lim), ∀ (n : ℕ) S T,
        RepresentsJet n S G → RepresentsJet n T H →
          ∀ i j, (S.map Subtype.val * T.map Subtype.val - 1) i j ∈ orderGE a (b + d + n) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨Y, hY⟩
    obtain ⟨d, x, hx⟩ := exists_forall_jetLaurentSeries_eq a (fun p : ι × ι ↦ Y p.1 p.2)
    let H := Matrix.of (fun i j ↦ x (i, j))
    have he : H.map (jetLaurentSeries a d) = Y := Matrix.ext fun i j ↦ hx (i, j)
    exact ⟨d, H, (map_jetLaurentSeries_mul_eq_one_iff G H).mp (by rw [he, hY])⟩
  · rintro ⟨d, H, hH⟩
    exact ⟨_, (map_jetLaurentSeries_mul_eq_one_iff G H).mpr hH⟩

end TauCeti.meromorphicGerms
