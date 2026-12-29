/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle
public import TauCeti.Algebra.Homology.TotalComplex.UpNat.ModuleCat

/-!
# The column filtration of a bicomplex of modules

Let `K` be a bicomplex of modules over a commutative ring, indexed by `ℕ × ℕ` and with cohomological
differentials. Its total complex is filtered by columns: `Fˢ` is spanned by the elements of
bidegree `(s', t)` with `s ≤ s'` (`HomologicalComplex₂.totalColumnFiltration`). On an element of
bidegree `(s, t)` the horizontal part of the differential raises the filtration by one, and the
vertical part keeps it. So the first page is the vertical cohomology of the columns,

`E₁^{s,s+t} ≅ Hᵗ(K^{s,•})`   (`HomologicalComplex₂.columnHomologyEquivPageOne`),

and `d₁` is the map induced by the horizontal differential
(`HomologicalComplex₂.pageD_columnHomologyEquivPageOne`). So the second page is the horizontal
cohomology of the vertical cohomology,

`E₂^{s,s+t} ≅ Hˢ(s ↦ Hᵗ(K^{s,•}))`   (`HomologicalComplex₂.columnHomologyEquivPageTwo`).

As in `CochainComplex.SubmoduleFiltration.page`, the pages are indexed by the filtration degree and
the total degree.

The spectral sequence of the column filtration of a bicomplex with homological differentials, in any
abelian category, is `HomologicalComplex₂.columnFiltrationSpectralSequence`. The filtration here is
by submodules, so that products on the pages can be constructed from conditions on elements.

## Main definitions and results

* `HomologicalComplex₂.totalColumnFiltration`: the filtration of the total complex by columns.
* `HomologicalComplex₂.mem_totalColumnFiltration_iff`: its description by components.
* `HomologicalComplex₂.columnHomologyEquivPageOne`: the first page.
* `HomologicalComplex₂.pageD_columnHomologyEquivPageOne`: the first differential.
* `HomologicalComplex₂.columnHomologyComplex`: the complex `s ↦ Hᵗ(K^{s,•})` of the vertical
  cohomology modules.
* `HomologicalComplex₂.columnHomologyEquivPageTwo`: the second page, characterized on classes of
  cocycles by `HomologicalComplex₂.pageSuccEquiv_columnHomologyEquivPageTwo`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Section 2.4, for the spectral
  sequences of a double complex.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape CochainComplex.SubmoduleFiltration

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [CommRing R]

section Filtration

variable (K : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ))

/-- The submodule of the elements of degree `n` of the total complex spanned by those of bidegree
`(s', t)` with `s ≤ s'`. -/
private def columnSpan (s : ℤ) (n : ℕ) : Submodule R ((K.total (up ℕ)).X n) :=
  ⨆ i : {i : ℕ × ℕ // i.1 + i.2 = n ∧ s ≤ i.1},
    LinearMap.range (K.ιTotal (up ℕ) i.val.1 i.val.2 n i.property.1).hom

private theorem ιTotal_mem_columnSpan {s : ℤ} {s' t n : ℕ} (h : s' + t = n) (hs : s ≤ s')
    (x : (K.X s').X t) : (K.ιTotal (up ℕ) s' t n h).hom x ∈ K.columnSpan s n :=
  Submodule.mem_iSup_of_mem (p := fun i : {i : ℕ × ℕ // i.1 + i.2 = n ∧ s ≤ i.1} ↦
    LinearMap.range (K.ιTotal (up ℕ) i.val.1 i.val.2 n i.property.1).hom) ⟨(s', t), h, hs⟩ ⟨x, rfl⟩

/-- **The filtration of the total complex by columns**: `Fˢ` is spanned by the elements of bidegree
`(s', t)` with `s ≤ s'`. -/
def totalColumnFiltration : CochainComplex.SubmoduleFiltration (K.total (up ℕ)) where
  F := K.columnSpan
  antitone n s s' h := iSup_le fun i ↦ by
    rintro _ ⟨x, rfl⟩
    exact K.ιTotal_mem_columnSpan i.property.1 (h.trans i.property.2) x
  d_mem s n x hx := by
    refine Submodule.iSup_induction _
      (motive := fun x ↦ ((K.total (up ℕ)).d n (n + 1)).hom x ∈ K.columnSpan s (n + 1)) hx ?_
      (by simp) fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy
    rintro ⟨⟨s', t⟩, h, hs⟩ _ ⟨x, rfl⟩
    dsimp only at h hs ⊢
    rw [K.total_d_ιTotal_apply _ _ _ h]
    exact add_mem (K.ιTotal_mem_columnSpan _ (by push_cast; omega) _)
      (zsmul_mem (K.ιTotal_mem_columnSpan _ hs _) _)

/-- An element of bidegree `(s', t)` lies in `Fˢ` for `s ≤ s'`. -/
theorem ιTotal_mem_totalColumnFiltration {s : ℤ} {s' t n : ℕ} (h : s' + t = n) (hs : s ≤ s')
    (x : (K.X s').X t) :
    (K.ιTotal (up ℕ) s' t n h).hom x ∈ K.totalColumnFiltration.F s n :=
  K.ιTotal_mem_columnSpan h hs x

/-- An additive property holds for all elements of `Fˢ` in degree `n` as soon as it holds for the
elements of bidegree `(s', t)` with `s ≤ s'` and `s' + t = n`. -/
@[elab_as_elim]
theorem totalColumnFiltration_induction {s : ℤ} {n : ℕ}
    {motive : ∀ x : (K.total (up ℕ)).X n, x ∈ K.totalColumnFiltration.F s n → Prop}
    (zero : motive 0 (zero_mem _))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x + y) (add_mem hx hy))
    (ι : ∀ (s' t : ℕ) (h : s' + t = n) (hs : s ≤ s') (x : (K.X s').X t),
      motive ((K.ιTotal (up ℕ) s' t n h).hom x) (K.ιTotal_mem_totalColumnFiltration h hs x))
    {x : (K.total (up ℕ)).X n} (hx : x ∈ K.totalColumnFiltration.F s n) : motive x hx :=
  Submodule.iSup_induction' _ (motive := motive)
    (by rintro ⟨⟨s', t⟩, h, hs⟩ _ ⟨x, rfl⟩; exact ι s' t h hs x) zero add hx

/-- An element of the total complex lies in `Fˢ` if and only if its components of bidegree `(s', t)`
with `s' < s` vanish. -/
theorem mem_totalColumnFiltration_iff {s : ℤ} {n : ℕ} {x : (K.total (up ℕ)).X n} :
    x ∈ K.totalColumnFiltration.F s n ↔
      ∀ (s' t : ℕ) (h : s' + t = n), (s' : ℤ) < s →
        (K.πTotalProduct (up ℕ) s' t n h).hom ((K.totalToTotalProduct.f n).hom x) = 0 := by
  refine ⟨fun hx s' t h hs ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using K.totalColumnFiltration_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | ι s'' t' h' hs' x =>
      exact K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _
        (by simp only [ne_eq, Prod.mk.injEq]; omega) x
  · rw [← K.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply n x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi : i.val.1 + i.val.2 = n := Finset.mem_antidiagonal.1 i.property
    by_cases hs : s ≤ i.val.1
    · exact K.ιTotal_mem_totalColumnFiltration hi hs _
    · rw [hx _ _ hi (by omega), map_zero]
      exact zero_mem _

/-- The filtration is exhaustive: `Fˢ` is everything for `s ≤ 0`. -/
theorem totalColumnFiltration_F_eq_top_of_nonpos {s : ℤ} (hs : s ≤ 0) (n : ℕ) :
    K.totalColumnFiltration.F s n = ⊤ :=
  (Submodule.eq_top_iff').2 fun _ ↦ K.mem_totalColumnFiltration_iff.2 fun _ _ _ h ↦ by omega

/-- The filtration is bounded: `Fˢ` vanishes in the degrees below `s`. -/
theorem totalColumnFiltration_F_eq_bot_of_lt {s : ℤ} {n : ℕ} (hs : n < s) :
    K.totalColumnFiltration.F s n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  induction hx using K.totalColumnFiltration_induction with
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | ι s' t h hs' x => omega

/-- No differential `d_{r'}`, `r' ≥ r`, leaves the position `(s, n)` when `n + 1 < s + r`: the
condition of `CochainComplex.SubmoduleFiltration.pageToHomologyGr`. -/
theorem totalColumnFiltration_F_inf_map_d_eq_bot {r s : ℤ} {n : ℕ} (h : n + 1 < s + r) :
    K.totalColumnFiltration.F (s + r) (n + 1) ⊓
      (K.totalColumnFiltration.F s n).map ((K.total (up ℕ)).d n (n + 1)).hom = ⊥ := by
  rw [K.totalColumnFiltration_F_eq_bot_of_lt (by push_cast; omega), bot_inf_eq]

/-- An element of `Fˢ` is congruent modulo `Fˢ⁺¹` to its component in the column `s`. -/
theorem sub_ιTotal_πTotalProduct_totalToTotalProduct_mem {s t n : ℕ} (h : s + t = n)
    {x : (K.total (up ℕ)).X n} (hx : x ∈ K.totalColumnFiltration.F s n) :
    x - (K.ιTotal (up ℕ) s t n h).hom
        ((K.πTotalProduct (up ℕ) s t n h).hom ((K.totalToTotalProduct.f n).hom x)) ∈
      K.totalColumnFiltration.F (s + 1) n := by
  refine K.mem_totalColumnFiltration_iff.2 fun s' t' h' hs ↦ ?_
  rw [map_sub, map_sub, sub_eq_zero]
  obtain hs | rfl : s' < s ∨ s' = s := by omega
  · rw [K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _
        (by simp only [ne_eq, Prod.mk.injEq]; omega),
      K.mem_totalColumnFiltration_iff.1 hx s' t' h' (by omega)]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  · obtain rfl : t = t' := by omega
    rw [ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply]

/-- The component in the column `s` of the differential of an element of `Fˢ` is, up to the sign
`(-1)ˢ`, the vertical differential of its component in the column `s`. -/
theorem πTotalProduct_totalToTotalProduct_total_d_apply {s t n : ℕ} (h : s + t = n)
    {x : (K.total (up ℕ)).X n} (hx : x ∈ K.totalColumnFiltration.F s n) :
    (K.πTotalProduct (up ℕ) s (t + 1) (n + 1) (by simp; omega)).hom
        ((K.totalToTotalProduct.f (n + 1)).hom (((K.total (up ℕ)).d n (n + 1)).hom x)) =
      (-1 : ℤ) ^ s • ((K.X s).d t (t + 1)).hom
        ((K.πTotalProduct (up ℕ) s t n h).hom ((K.totalToTotalProduct.f n).hom x)) := by
  induction hx using K.totalColumnFiltration_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, smul_add]
  | ι s' t' h' hs x =>
    rw [K.total_d_ιTotal_apply _ _ _ h', map_add, map_add, map_zsmul, map_zsmul,
      K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _
        (by simp only [ne_eq, Prod.mk.injEq]; omega)]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, zero_add]
    obtain hs | rfl : s < s' ∨ s = s' := by omega
    · rw [K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _
          (by simp only [ne_eq, Prod.mk.injEq]; omega),
        K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _
          (by simp only [ne_eq, Prod.mk.injEq]; omega)]
      simp
    · obtain rfl : t = t' := by omega
      rw [ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply,
        ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply]

end Filtration

section FirstPage

variable (K : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ))

/-- A vertical cocycle in the column `s` is an almost cycle of the first page: its differential is
horizontal, hence lies in `Fˢ⁺¹`. -/
theorem ιTotal_mem_almostCycles {s t n : ℕ} (h : s + t = n) {x : (K.X s).X t}
    (hx : ((K.X s).d t (t + 1)).hom x = 0) :
    (K.ιTotal (up ℕ) s t n h).hom x ∈ K.totalColumnFiltration.almostCycles 1 s n := by
  refine (mem_almostCycles_iff _).2
    ⟨K.ιTotal_mem_totalColumnFiltration h le_rfl x, ?_⟩
  rw [K.total_d_ιTotal_apply _ _ _ h, hx, map_zero, smul_zero, add_zero]
  exact K.ιTotal_mem_totalColumnFiltration _ (by push_cast; rfl) _

/-- The map from the vertical cocycles of the column `s` to the first page. -/
private def columnCyclesToPageOne (s t n : ℕ) (h : s + t = n) :
    LinearMap.ker ((K.X s).d t (t + 1)).hom →ₗ[R] K.totalColumnFiltration.page 1 s n :=
  Submodule.mkQ _ ∘ₗ ((K.ιTotal (up ℕ) s t n h).hom.restrict
    fun _ hx ↦ K.ιTotal_mem_almostCycles h (LinearMap.mem_ker.1 hx))

private theorem columnCyclesToPageOne_apply (s t n : ℕ) (h : s + t = n)
    (x : LinearMap.ker ((K.X s).d t (t + 1)).hom) :
    K.columnCyclesToPageOne s t n h x = Submodule.Quotient.mk
      ⟨(K.ιTotal (up ℕ) s t n h).hom x, K.ιTotal_mem_almostCycles h x.property⟩ :=
  rfl

private theorem columnCyclesToPageOne_surjective (s t n : ℕ) (h : s + t = n) :
    Function.Surjective (K.columnCyclesToPageOne s t n h) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨hxF, hdx⟩ := (mem_almostCycles_iff _).1 hx
  have hd := K.πTotalProduct_totalToTotalProduct_total_d_apply h hxF
  rw [K.mem_totalColumnFiltration_iff.1 hdx _ _ _ (by omega)] at hd
  have hd' : ((K.X s).d t (t + 1)).hom
      ((K.πTotalProduct (up ℕ) s t n h).hom ((K.totalToTotalProduct.f n).hom x)) = 0 :=
    (IsUnit.smul_eq_zero ((isUnit_one.neg).pow s)).1 hd.symm
  refine ⟨⟨_, hd'⟩, ?_⟩
  rw [columnCyclesToPageOne_apply, Submodule.mkQ_apply, eq_comm, page_mk_eq_mk_iff]
  refine Submodule.mem_sup_left ?_
  rw [almostCycles_eq_F_of_nonpos _ (by omega)]
  exact K.sub_ιTotal_πTotalProduct_totalToTotalProduct_mem h hxF

/-- A vertical cocycle which vanishes on the first page is a vertical coboundary. -/
private theorem mem_range_of_columnCyclesToPageOne_eq_zero (s t n : ℕ) (h : s + t = n)
    (x : LinearMap.ker ((K.X s).d t (t + 1)).hom) (hx : K.columnCyclesToPageOne s t n h x = 0) :
    (x : (K.X s).X t) ∈ LinearMap.range ((K.X s).d ((up ℕ).prev t) t).hom := by
  rw [columnCyclesToPageOne_apply, page_mk_eq_zero_iff, almostCycles_eq_F_of_nonpos _ (by omega)]
    at hx
  -- `x = a + b` with `a` in `Fˢ⁺¹`, whose component in the column `s` is `0`, and `b` a boundary
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  have e := congrArg
    (fun y ↦ (K.πTotalProduct (up ℕ) s t n h).hom ((K.totalToTotalProduct.f n).hom y)) hab
  dsimp only at e
  rw [map_add, map_add, K.mem_totalColumnFiltration_iff.1 ha _ _ _ (by omega), zero_add,
    ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply] at e
  rw [← e]
  cases n with
  | zero =>
    rw [almostBoundaries_zero, Submodule.mem_bot] at hb
    rw [hb, map_zero, map_zero]
    exact zero_mem _
  | succ n =>
    obtain ⟨c, hc, rfl⟩ := (mem_almostBoundaries_succ_iff _).1 hb
    have hc := mem_F_of_mem_almostCycles _ hc
    rw [show (s : ℤ) - (1 - 1) = s by omega] at hc
    cases t with
    | zero =>
      have : K.totalColumnFiltration.F s n = ⊥ := K.totalColumnFiltration_F_eq_bot_of_lt (by omega)
      rw [this, Submodule.mem_bot] at hc
      rw [hc, map_zero, map_zero, map_zero]
      exact zero_mem _
    | succ t =>
      rw [K.πTotalProduct_totalToTotalProduct_total_d_apply (by omega) hc,
        CochainComplex.prev_nat_succ]
      exact zsmul_mem (LinearMap.mem_range_self _ _) _

/-- A vertical coboundary vanishes on the first page: `d_v y` is `± d y` up to the horizontal
differential of `y`, which lies in `Fˢ⁺¹`. -/
private theorem columnCyclesToPageOne_eq_zero_of_mem_range (s t n : ℕ) (h : s + t = n)
    (x : LinearMap.ker ((K.X s).d t (t + 1)).hom)
    (hx : (x : (K.X s).X t) ∈ LinearMap.range ((K.X s).d ((up ℕ).prev t) t).hom) :
    K.columnCyclesToPageOne s t n h x = 0 := by
  rw [columnCyclesToPageOne_apply, page_mk_eq_zero_iff, almostCycles_eq_F_of_nonpos _ (by omega)]
  dsimp only
  obtain ⟨y, hy⟩ := hx
  cases t with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by simp)] at hy
    rw [← hy]
    simp
  | succ t =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨s + t, by omega⟩
    revert y
    rw [CochainComplex.prev_nat_succ]
    intro y hy
    have hd := K.total_d_ιTotal_apply s t m (by omega) y
    rw [← hy]
    refine Submodule.mem_sup.2 ⟨-((-1 : ℤ) ^ s • (K.ιTotal (up ℕ) (s + 1) t (m + 1)
      (by simp; omega)).hom (((K.d s (s + 1)).f t).hom y)), neg_mem (zsmul_mem
        (K.ιTotal_mem_totalColumnFiltration _ (by push_cast; rfl) _) _),
      ((K.total (up ℕ)).d m (m + 1)).hom ((-1 : ℤ) ^ s • (K.ιTotal (up ℕ) s t m
        (by simp; omega)).hom y), ?_, ?_⟩
    · refine (mem_almostBoundaries_succ_iff _).2
        ⟨_, ?_, rfl⟩
      rw [almostCycles_eq_F_of_nonpos _ (by omega)]
      exact zsmul_mem (K.ιTotal_mem_totalColumnFiltration _ (by omega) _) _
    · rw [map_zsmul, hd, smul_add, smul_smul, ← mul_pow]
      simp

/-- **The first page of the column filtration** is the vertical cohomology of the columns:
`E₁^{s,n} ≅ Hᵗ(K^{s,•})` for `s + t = n`. The class of a vertical cocycle `x` corresponds to the
class of `x` as an element of the total complex
(`HomologicalComplex₂.columnHomologyEquivPageOne_moduleCatKerHomologyClass`). -/
def columnHomologyEquivPageOne (s t n : ℕ) (h : s + t = n) :
    (K.X s).homology t ≃ₗ[R] K.totalColumnFiltration.page 1 s n :=
  (K.X s).homologyLinearEquivOfSurjective (CochainComplex.next ℕ t) rfl
    (K.columnCyclesToPageOne s t n h) (K.columnCyclesToPageOne_surjective s t n h)
    fun x ↦
      ⟨K.mem_range_of_columnCyclesToPageOne_eq_zero s t n h x,
        K.columnCyclesToPageOne_eq_zero_of_mem_range s t n h x⟩

/-- The identification of the first page sends the class of a vertical cocycle `x` to the class of
`x` as an element of the total complex. -/
@[simp]
theorem columnHomologyEquivPageOne_moduleCatKerHomologyClass (s t n : ℕ) (h : s + t = n)
    (x : LinearMap.ker ((K.X s).d t (t + 1)).hom) :
    K.columnHomologyEquivPageOne s t n h
        ((K.X s).moduleCatKerHomologyClass (CochainComplex.next ℕ t) x) =
      Submodule.Quotient.mk ⟨(K.ιTotal (up ℕ) s t n h).hom x,
        K.ιTotal_mem_almostCycles h x.property⟩ :=
  (K.X s).homologyLinearEquivOfSurjective_moduleCatKerHomologyClass _ _ _ _ _ x

/-- **The first differential** of the column filtration is the map induced on the vertical
cohomology by the horizontal differential. -/
theorem pageD_columnHomologyEquivPageOne (s t n : ℕ) (h : s + t = n) (x : (K.X s).homology t) :
    K.totalColumnFiltration.pageD 1 s (s + 1 : ℕ) (by push_cast; rfl) n
        (K.columnHomologyEquivPageOne s t n h x) =
      K.columnHomologyEquivPageOne (s + 1) t (n + 1) (by omega)
        ((HomologicalComplex.homologyMap (K.d s (s + 1)) t).hom x) := by
  obtain ⟨x, rfl⟩ := (K.X s).moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ t) x
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    columnHomologyEquivPageOne_moduleCatKerHomologyClass,
    columnHomologyEquivPageOne_moduleCatKerHomologyClass, pageD_mk]
  congr 1
  ext1
  rw [coe_almostCyclesD_apply, K.total_d_ιTotal_apply _ _ _ h,
    LinearMap.mem_ker.1 x.property, map_zero, smul_zero, add_zero]

end FirstPage

section SecondPage

variable (K : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ))

/-- The complex `s ↦ Hᵗ(K^{s,•})` of the vertical cohomology modules of the columns, with the
differential induced by the horizontal differential. -/
abbrev columnHomologyComplex (t : ℕ) : CochainComplex (ModuleCat.{v} R) ℕ :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (up ℕ) t).mapHomologicalComplex
    (up ℕ)).obj K

/-- The differential of the complex of vertical cohomology modules sends the class of a vertical
cocycle to the class of its horizontal differential. -/
theorem columnHomologyComplex_d_moduleCatKerHomologyClass (s t : ℕ)
    (x : LinearMap.ker ((K.X s).d t (t + 1)).hom) :
    ((K.columnHomologyComplex t).d s (s + 1)).hom
        ((K.X s).moduleCatKerHomologyClass (CochainComplex.next ℕ t) x) =
      (K.X (s + 1)).moduleCatKerHomologyClass (CochainComplex.next ℕ t)
        ⟨((K.d s (s + 1)).f t).hom x,
          (K.d s (s + 1)).d_apply_eq_zero_of_d_apply_eq_zero t (t + 1) x x.property⟩ :=
  HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ (K.d s (s + 1)) x

/-- The first page vanishes in negative filtration degrees. -/
private theorem page_one_eq_zero_of_neg {s : ℤ} (hs : s < 0) (n : ℕ)
    (x : K.totalColumnFiltration.page 1 s n) : x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, page_mk_eq_zero_iff, almostCycles_eq_F_of_nonpos _ (by omega),
    K.totalColumnFiltration_F_eq_top_of_nonpos (by omega)]
  exact Submodule.mem_sup_left Submodule.mem_top

/-- A class of the first page is a `d₁`-cycle if and only if the corresponding vertical cohomology
class is a cocycle for the horizontal differential. -/
theorem columnHomologyEquivPageOne_mem_cycles_iff (s t n : ℕ) (h : s + t = n)
    (x : (K.X s).homology t) :
    K.columnHomologyEquivPageOne s t n h x ∈
        TauCeti.BigradedDifferential.cycles (K.totalColumnFiltration.pageD 1) s n ↔
      ((K.columnHomologyComplex t).d s (s + 1)).hom x = 0 := by
  rw [TauCeti.BigradedDifferential.mem_cycles_iff]
  exact (Eq.congr_left (K.pageD_columnHomologyEquivPageOne s t n h x)).trans
    (LinearEquiv.map_eq_zero_iff _)

/-- A class of the first page is a `d₁`-boundary if and only if the corresponding vertical
cohomology class is a coboundary for the horizontal differential. -/
theorem columnHomologyEquivPageOne_mem_boundaries_iff (s t n : ℕ) (h : s + t = n)
    (x : (K.X s).homology t) :
    K.columnHomologyEquivPageOne s t n h x ∈
        TauCeti.BigradedDifferential.boundaries (K.totalColumnFiltration.pageD 1) s n ↔
      x ∈ LinearMap.range ((K.columnHomologyComplex t).d ((up ℕ).prev s) s).hom := by
  cases s with
  | zero =>
    -- there are no horizontal coboundaries, and the first page vanishes in filtration degree `-1`
    have hd : (K.columnHomologyComplex t).d ((up ℕ).prev 0) 0 = 0 :=
      HomologicalComplex.shape _ _ _ (by simp)
    rw [hd, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot,
      ← LinearEquiv.map_eq_zero_iff (K.columnHomologyEquivPageOne 0 t n h)]
    cases n with
    | zero => rw [TauCeti.BigradedDifferential.boundaries_zero, Submodule.mem_bot]
    | succ n =>
      rw [TauCeti.BigradedDifferential.mem_boundaries_succ_iff]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hx ↦ ⟨0, by rw [map_zero, hx]⟩⟩
      rw [← hw, K.page_one_eq_zero_of_neg (by simp) n w, map_zero]
  | succ s =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨s + t, by omega⟩
    have hs : ((s + 1 : ℕ) : ℤ) - 1 = s := by push_cast; ring
    rw [TauCeti.BigradedDifferential.mem_boundaries_succ_iff, CochainComplex.prev_nat_succ]
    -- the source of `d₁` is the first page in filtration degree `s`, the cohomology of a column
    have key : ∀ (a : ℤ) (_ : a = s) (ha' : a + 1 = (s + 1 : ℕ)),
        (∃ w, K.totalColumnFiltration.pageD 1 a (s + 1 : ℕ) ha' m w =
          K.columnHomologyEquivPageOne (s + 1) t (m + 1) h x) ↔
        x ∈ LinearMap.range ((K.columnHomologyComplex t).d s (s + 1)).hom := by
      rintro _ rfl ha'
      refine (K.columnHomologyEquivPageOne s t m (by omega)).surjective.exists.trans ?_
      refine exists_congr fun y ↦ ?_
      rw [K.pageD_columnHomologyEquivPageOne]
      exact (K.columnHomologyEquivPageOne (s + 1) t (m + 1) h).injective.eq_iff
    exact key _ hs _

/-- The map from the horizontal cocycles of the vertical cohomology to the second page. -/
private def columnHomologyCyclesToPageTwo (s t n : ℕ) (h : s + t = n) :
    LinearMap.ker ((K.columnHomologyComplex t).d s (s + 1)).hom →ₗ[R]
      K.totalColumnFiltration.page 2 s n :=
  (K.totalColumnFiltration.pageSuccEquiv 1 s n).symm.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ
    (K.columnHomologyEquivPageOne s t n h).toLinearMap.restrict
      fun x hx ↦ (K.columnHomologyEquivPageOne_mem_cycles_iff s t n h x).2 (LinearMap.mem_ker.1 hx)

private theorem pageSuccEquiv_columnHomologyCyclesToPageTwo (s t n : ℕ) (h : s + t = n)
    (x : LinearMap.ker ((K.columnHomologyComplex t).d s (s + 1)).hom) :
    K.totalColumnFiltration.pageSuccEquiv 1 s n (K.columnHomologyCyclesToPageTwo s t n h x) =
      Submodule.Quotient.mk ⟨K.columnHomologyEquivPageOne s t n h x.val,
        (K.columnHomologyEquivPageOne_mem_cycles_iff s t n h _).2
          (LinearMap.mem_ker.1 x.property)⟩ :=
  LinearEquiv.apply_symm_apply _ _

private theorem columnHomologyCyclesToPageTwo_surjective (s t n : ℕ) (h : s + t = n) :
    Function.Surjective (K.columnHomologyCyclesToPageTwo s t n h) := by
  intro y
  obtain ⟨⟨z, hz⟩, hy⟩ :=
    Submodule.mkQ_surjective _ (K.totalColumnFiltration.pageSuccEquiv 1 s n y)
  obtain ⟨x, rfl⟩ := (K.columnHomologyEquivPageOne s t n h).surjective z
  refine ⟨⟨x, LinearMap.mem_ker.2 ((K.columnHomologyEquivPageOne_mem_cycles_iff s t n h x).1 hz)⟩,
    (K.totalColumnFiltration.pageSuccEquiv 1 s n).injective ?_⟩
  rw [pageSuccEquiv_columnHomologyCyclesToPageTwo, ← hy, Submodule.mkQ_apply]

private theorem columnHomologyCyclesToPageTwo_eq_zero_iff (s t n : ℕ) (h : s + t = n)
    (x : LinearMap.ker ((K.columnHomologyComplex t).d s (s + 1)).hom) :
    K.columnHomologyCyclesToPageTwo s t n h x = 0 ↔
      (x : (K.columnHomologyComplex t).X s) ∈
        LinearMap.range ((K.columnHomologyComplex t).d ((up ℕ).prev s) s).hom := by
  rw [← LinearEquiv.map_eq_zero_iff (K.totalColumnFiltration.pageSuccEquiv 1 s n),
    pageSuccEquiv_columnHomologyCyclesToPageTwo, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype]
  exact K.columnHomologyEquivPageOne_mem_boundaries_iff s t n h _

/-- **The second page of the column filtration** is the horizontal cohomology of the vertical
cohomology of the columns: `E₂^{s,n} ≅ Hˢ(s ↦ Hᵗ(K^{s,•}))` for `s + t = n`. It is characterized by
`HomologicalComplex₂.pageSuccEquiv_columnHomologyEquivPageTwo`: under the isomorphism of the second
page with the cohomology of `d₁`, the class of a horizontal cocycle `x` corresponds to the class of
the element of the first page given by `x`. -/
def columnHomologyEquivPageTwo (s t n : ℕ) (h : s + t = n) :
    (K.columnHomologyComplex t).homology s ≃ₗ[R] K.totalColumnFiltration.page 2 s n :=
  (K.columnHomologyComplex t).homologyLinearEquivOfSurjective (CochainComplex.next ℕ s) rfl
    (K.columnHomologyCyclesToPageTwo s t n h) (K.columnHomologyCyclesToPageTwo_surjective s t n h)
    (K.columnHomologyCyclesToPageTwo_eq_zero_iff s t n h)

/-- Under the isomorphism of the second page with the cohomology of `d₁`, the identification of the
second page sends the class of a horizontal cocycle `x` of vertical cohomology classes to the class
of the element of the first page given by `x`. -/
theorem pageSuccEquiv_columnHomologyEquivPageTwo (s t n : ℕ) (h : s + t = n)
    (x : LinearMap.ker ((K.columnHomologyComplex t).d s (s + 1)).hom) :
    K.totalColumnFiltration.pageSuccEquiv 1 s n (K.columnHomologyEquivPageTwo s t n h
        ((K.columnHomologyComplex t).moduleCatKerHomologyClass (CochainComplex.next ℕ s) x)) =
      Submodule.Quotient.mk ⟨K.columnHomologyEquivPageOne s t n h x.val,
        (K.columnHomologyEquivPageOne_mem_cycles_iff s t n h _).2
          (LinearMap.mem_ker.1 x.property)⟩ := by
  rw [columnHomologyEquivPageTwo,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass]
  exact K.pageSuccEquiv_columnHomologyCyclesToPageTwo s t n h x

end SecondPage

end HomologicalComplex₂
