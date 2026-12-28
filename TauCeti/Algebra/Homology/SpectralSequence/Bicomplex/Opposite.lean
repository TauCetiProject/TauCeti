/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Pairing
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Opposite

/-!
# The column filtration of a bicomplex and of the opposite bicomplex

Let `K` be a first-quadrant bicomplex of modules over a commutative ring with cohomological
differentials, and `K'` a bicomplex in the opposite of the category of modules with homological
differentials which is isomorphic to `K` with the opposite differentials
(`HomologicalComplex₂.opFunctor`). There are two spectral sequences for the filtration by columns:

* that of the filtration of `Tot K` by the submodules of elements of column degree `≥ s`
  (`HomologicalComplex₂.totalColumnFiltration`), whose pages consist of classes of almost cycles,
  and on which a pairing of bicomplexes induces products
  (`HomologicalComplex₂.Pairing.pageProduct`);
* `HomologicalComplex₂.columnFiltrationSpectralSequence` of `K'`, a spectral sequence in the
  opposite category, whose abutment is the homology of the total complex
  (`HomologicalComplex₂.columnFiltrationAbutmentIso`).

This file shows that they are opposite to each other. The total complex of `K'.flip` is the opposite
of `Tot K`, by the sign `(-1)^{st}` on the summand of bidegree `(s, t)`
(`HomologicalComplex₂.flipTotalIsoOp`), and the filtration of `Tot K'.flip` is the dual of that of
`Tot K` (`HomologicalComplex₂.rowFiltration_flip_eq_opFiltration`). So for `r ≥ 1` the classical
entry `E_r^{s,t}` of the spectral sequence of `K'`, the module `HomologicalComplex₂.columnPage`, is
the page `r` of the filtration of `Tot K` in filtration degree `s` and total degree `s + t`
(`HomologicalComplex₂.pageEquivColumnPage`), compatibly with the differentials
`d_r : E_r^{s,t} ⟶ E_r^{s+r,t-r+1}` (`HomologicalComplex₂.columnPageD_pageEquivColumnPage`).

A pairing `K₁ ⊗ K₂ ⟶ K₀` therefore induces products

`E_r^{s,t} × E_r^{s',t'} ⟶ E_r^{s+s',t+t'}`

on all pages of the spectral sequences of `K₁'`, `K₂'` and `K₀'`
(`HomologicalComplex₂.Pairing.columnPageProduct`), and every differential is a derivation,
`d_r (x y) = d_r(x) y + (-1)^{s+t} x d_r(y)`
(`HomologicalComplex₂.Pairing.columnPageD_columnPageProduct`).

The isomorphism of page `r + 1` with the cohomology of page `r` which is part of the structure of a
spectral sequence is not compared here with
`CochainComplex.SubmoduleFiltration.pageSuccEquiv`. In particular, the identification of the second
page of `K'` obtained from `HomologicalComplex₂.columnHomologyEquivPageTwo` through
`HomologicalComplex₂.pageEquivColumnPage` is not compared with
`HomologicalComplex₂.columnFiltrationSpectralSequenceSecondPageXIso`.

## Main definitions

* `HomologicalComplex₂.flipTotalIsoOp`: the total complex of `K'.flip` is the opposite of `Tot K`.
* `HomologicalComplex₂.columnPage`, `HomologicalComplex₂.columnPageD`: the entries `E_r^{s,t}` and
  the differentials of the column-filtration spectral sequence of a bicomplex in an opposite
  category, in the classical cohomological indexing.
* `HomologicalComplex₂.pageEquivColumnPage`: their identification with pages of almost cycles.
* `HomologicalComplex₂.Pairing.columnPageProduct`: the products on the pages.

## Main results

* `HomologicalComplex₂.exists_toTotalRowsGE_comp_eq`: a map out of the total complex which vanishes
  on the rows `< s` factors through the total complex of the rows `≥ s`.
* `HomologicalComplex₂.rowFiltration_flip_eq_opFiltration`: the filtrations are dual to each other.
* `HomologicalComplex₂.columnPageD_pageEquivColumnPage`: the comparison of the differentials.
* `HomologicalComplex₂.Pairing.columnPageProduct_pageEquivColumnPage`: on almost cycles, the product
  is `HomologicalComplex₂.Pairing.pageProduct`.
* `HomologicalComplex₂.Pairing.columnPageD_columnPageProduct`: the Leibniz rule.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.3 and §2.4.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape Opposite CochainComplex.SubmoduleFiltration

universe v u

namespace HomologicalComplex₂

/-! ### Maps out of the total complex of the rows `≥ s` -/

section Factor

variable {C : Type*} [Category* C] [Abelian C] (K : HomologicalComplex₂ C (down ℕ) (down ℕ))

/-- A map out of the total complex which vanishes on the summands of the rows `< s` factors through
the projection onto the total complex of the rows `≥ s`. -/
lemma exists_toTotalRowsGE_comp_eq {A : ChainComplex C ℕ} (f : K.total (down ℕ) ⟶ A) (s : ℕ)
    (hf : ∀ (p q n : ℕ) (h : p + q = n), q < s → K.ιTotal (down ℕ) p q n h ≫ f.f n = 0) :
    ∃ g : K.totalRowsGE s ⟶ A, K.toTotalRowsGE s ≫ g = f := by
  induction s with
  | zero => exact ⟨f, by simp⟩
  | succ s ih =>
    obtain ⟨g, rfl⟩ := ih fun p q n h hq ↦ hf p q n h (by omega)
    have hg : K.totalRowι s ≫ g = 0 := by
      ext n
      by_cases hn : n < s
      · rw [HomologicalComplex.comp_f, (K.isZero_totalRowsGE_X s n hn).eq_zero_of_tgt
          ((K.totalRowι s).f n), zero_comp, HomologicalComplex.zero_f]
      · obtain ⟨p, rfl⟩ : ∃ p, n = p + s := ⟨n - s, by omega⟩
        rw [← cancel_epi (K.totalRowXIso s p).inv, HomologicalComplex.comp_f,
          totalRowXIso_inv_totalRowι_f_assoc, ← ιTotal_toTotalRowsGE_f, Category.assoc,
          ← HomologicalComplex.comp_f, hf p s (p + s) rfl (by omega)]
        simp
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc'
      (K.totalRowShortComplex_shortExact s).gIsCokernel g hg
    exact ⟨l, by rw [← toTotalRowsGE_comp_totalRowsGEMap, Category.assoc]; exact congrArg _ hl⟩

end Factor

/-! ### The total complex of the opposite bicomplex and its filtration -/

variable {R : Type u} [CommRing R]

section Filtration

variable (K : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ))
  {K' : HomologicalComplex₂ (ModuleCat.{v} R)ᵒᵖ (down ℕ) (down ℕ)}
  (ε : K' ≅ (opFunctor _ _ _).obj (op K))

/-- **The total complex of the opposite bicomplex.** If `K'` is isomorphic to `K` with the opposite
differentials, the total complex of `K'.flip` is the opposite of the total complex of `K`. On the
summand of bidegree `(s, t)` it is the sign `(-1)^{st}`, which comes from flipping `K'`
(`HomologicalComplex₂.ιTotal_flipTotalIsoOp_hom_f`). -/
def flipTotalIsoOp : K'.flip.total (down ℕ) ≅ (K.total (up ℕ)).op :=
  have : IsIso K.totalToTotalProduct :=
    isIso_totalToTotalProduct _ fun n ↦ (Finset.finite_toSet (Finset.antidiagonal n)).subset
      fun _ hx ↦ Finset.mem_coe.2 (Finset.mem_antidiagonal.2 hx.1)
  K'.totalFlipIso (down ℕ) ≪≫ total.mapIso ε (down ℕ) ≪≫
    (HomologicalComplex.opFunctor _ (up ℕ)).mapIso
      (asIso K.totalToTotalProduct ≪≫ K.totalProductIsoUnop (up ℕ)).op

/-- On the summand of bidegree `(s, t)`, the isomorphism `HomologicalComplex₂.flipTotalIsoOp` is
`(-1)^{st}` times the opposite of the projection of the total complex of `K` onto that summand. -/
@[reassoc]
lemma ιTotal_flipTotalIsoOp_hom_f (s t n : ℕ) (h : s + t = n) :
    K'.flip.ιTotal (down ℕ) t s n (by simp; omega) ≫ (K.flipTotalIsoOp ε).hom.f n =
      (-1 : ℤ) ^ (s * t) • ((ε.hom.f s).f t ≫
        (K.totalToTotalProduct.f n ≫ K.πTotalProduct (up ℕ) s t n h).op) := by
  rw [flipTotalIsoOp, Iso.trans_hom, Iso.trans_hom, HomologicalComplex.comp_f,
    ιTotal_totalFlipIso_f_hom_assoc, HomologicalComplex.comp_f, total.mapIso_hom,
    Linear.units_smul_comp, ιTotal_map_assoc, σ_down_ℕ, Units.smul_def]
  push_cast
  refine congrArg _ (congrArg _ ?_)
  -- The remaining component is the opposite of the comparison with the product total complex.
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ (K.totalToTotalProduct.f n).op)
    (congrArg Quiver.Hom.op (K.totalProductIsoUnop_hom_f_ιTotal_unop (up ℕ) s t n h))

/-- An element of `F^s` has no component in the columns `< s`. -/
private lemma ιTotal_opRestrict_eq_zero {s : ℤ} {p q n : ℕ} (h : p + q = n) (hq : q < s) :
    K'.flip.ιTotal (down ℕ) p q n h ≫
      (K.totalColumnFiltration.opRestrict (K.flipTotalIsoOp ε) s).f n = 0 := by
  have h₀ : (K.totalColumnFiltration.subcomplexι s).f n ≫ K.totalToTotalProduct.f n ≫
      K.πTotalProduct (up ℕ) q p n (by simp; omega) = 0 := by
    ext x
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      subcomplexι_f_apply]
    exact K.mem_totalColumnFiltration_iff.1 x.property q p (by omega) hq
  rw [opRestrict_f, ιTotal_flipTotalIsoOp_hom_f_assoc _ _ q p n (by omega),
    Preadditive.zsmul_comp, Category.assoc, ← op_comp, h₀, op_zero, comp_zero, smul_zero]

/-- In each degree, the projection onto the total complex of the rows `≥ s` of `K'.flip` factors
through the restriction to `F^s`: an element of `Tot K` without components in the columns `< s`
lies in `F^s`. -/
private lemma exists_opRestrict_comp_eq (s : ℤ) (n : ℕ) :
    ∃ g, (K.totalColumnFiltration.opRestrict (K.flipTotalIsoOp ε) s).f n ≫ g =
      (K'.flip.toTotalRowsGE s.toNat).f n := by
  let f := ((K.flipTotalIsoOp ε).inv.f n ≫ (K'.flip.toTotalRowsGE s.toNat).f n).unop
  have hf : ∀ y, f.hom y ∈ K.totalColumnFiltration.F s n := by
    refine fun y ↦ K.mem_totalColumnFiltration_iff.2 fun q p h hq ↦ ?_
    have h₁ : (K.totalToTotalProduct.f n ≫ K.πTotalProduct (up ℕ) q p n h).op ≫ f.op = 0 := by
      have h₂ := K'.flip.ιTotal_toTotalRowsGE_f_of_lt s.toNat p q n (by omega) (by omega)
      rw [← Category.comp_id (K'.flip.ιTotal _ _ _ _ _),
        ← HomologicalComplex.id_f, ← (K.flipTotalIsoOp ε).hom_inv_id, HomologicalComplex.comp_f,
        ιTotal_flipTotalIsoOp_hom_f_assoc _ _ q p n h, Preadditive.zsmul_comp,
        Preadditive.zsmul_comp] at h₂
      have h₃ := (IsUnit.smul_eq_zero ((isUnit_one.neg).pow (q * p))).1 h₂
      rwa [Category.assoc, Category.assoc, Preadditive.IsIso.comp_left_eq_zero] at h₃
    exact congrArg (fun φ ↦ φ.unop.hom y) h₁
  refine ⟨(ModuleCat.ofHom (LinearMap.codRestrict _ f.hom hf)).op, ?_⟩
  rw [opRestrict_f, Category.assoc, ← op_comp]
  have h : ModuleCat.ofHom (LinearMap.codRestrict _ f.hom hf) ≫
      (K.totalColumnFiltration.subcomplexι s).f n = f := by
    ext y
    exact subcomplexι_f_apply _ s n _
  rw [h]
  simp [f, ← HomologicalComplex.comp_f_assoc]

/-- If in each degree the map `g` factors through `f`, then the kernel of the extension of `f` is
contained in that of `g`. -/
private lemma kernelSubobject_extendMap_le {C ι ι' : Type*} [Category* C] [Abelian C]
    {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
    {X Y Z : HomologicalComplex C c} (f : X ⟶ Y) (g : X ⟶ Z) (h : ∀ i, ∃ l, f.f i ≫ l = g.f i) :
    kernelSubobject (HomologicalComplex.extendMap f e) ≤
      kernelSubobject (HomologicalComplex.extendMap g e) := by
  refine le_kernelSubobject _ _ ?_
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    obtain ⟨l, hl⟩ := h i
    have h₀ := HomologicalComplex.congr_hom
      (kernelSubobject_arrow_comp (HomologicalComplex.extendMap f e)) i'
    rw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ e hi] at h₀ ⊢
    rw [← hl, ← cancel_mono (Z.extendXIso e hi).hom]
    rw [← cancel_mono (Y.extendXIso e hi).hom] at h₀
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, HomologicalComplex.zero_f,
      zero_comp] at h₀ ⊢
    rw [reassoc_of% h₀, zero_comp]
  · exact (Z.isZero_extend_X e i' (by simpa using hi')).eq_of_tgt _ _

/-- **The column filtrations of a bicomplex and of its opposite are dual to each other**: the
filtration of `Tot K'.flip` by the rows `< s` is the kernel of the restriction to the piece `F^s` of
the column filtration of `Tot K`. -/
theorem rowFiltration_flip_eq_opFiltration (s : ℤ) :
    K'.flip.rowFiltration s = K.totalColumnFiltration.opFiltration (K.flipTotalIsoOp ε) s := by
  rw [rowFiltration_toNat, rowFiltration_natCast, opFiltration_eq]
  refine le_antisymm (kernelSubobject_extendMap_le _ _ _ fun n ↦ ?_)
    (kernelSubobject_extendMap_le _ _ _ fun n ↦ K.exists_opRestrict_comp_eq ε s n)
  obtain ⟨g, hg⟩ := K'.flip.exists_toTotalRowsGE_comp_eq
    (K.totalColumnFiltration.opRestrict (K.flipTotalIsoOp ε) s) s.toNat
    fun p q n h hq ↦ K.ιTotal_opRestrict_eq_zero ε h (by omega)
  exact ⟨g.f n, by rw [← hg, HomologicalComplex.comp_f]⟩

end Filtration

/-! ### The classical indexing of the pages -/

section ColumnPage

variable {C : Type*} [Category* C] [Abelian C] (K' : HomologicalComplex₂ Cᵒᵖ (down ℕ) (down ℕ))
  {r : ℤ} (hr : 1 ≤ r)

/-- **The entry `E_r^{s,t}`** of the spectral sequence of the column filtration of a bicomplex `K'`
in an opposite category, in the classical cohomological indexing, for `r ≥ 1`. It is the object of
`C` whose opposite is the object at `(-t - 2s, s)` of the page numbered `r + 1` of
`HomologicalComplex₂.columnFiltrationSpectralSequence`. -/
abbrev columnPage (s t : ℤ) : C :=
  unop ((K'.columnFiltrationSpectralSequence.page (r + 1)).X (-t - 2 * s, s))

/-- The differential of the page `r` of the spectral sequence of the column filtration of a
bicomplex in an opposite category, from `E_r^{s,t}` to `E_r^{s',t'}`. It is only nonzero for
`s' = s + r` and `t' = t - r + 1`. -/
abbrev columnPageD (s t s' t' : ℤ) :
    K'.columnPage hr s t ⟶ K'.columnPage hr s' t' :=
  ((K'.columnFiltrationSpectralSequence.page (r + 1)).d (-t' - 2 * s', s') (-t - 2 * s, s)).unop

end ColumnPage

/-! ### Comparison with the pages of almost cycles -/

section PageEquiv

variable (K : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ))
  {K' : HomologicalComplex₂ (ModuleCat.{v} R)ᵒᵖ (down ℕ) (down ℕ)}
  (ε : K' ≅ (opFunctor _ _ _).obj (op K))
  {r : ℤ} (hr : 1 ≤ r)

/-- **The pages of the two column filtrations agree.** The page `r ≥ 1` of the filtration of the
total complex of `K` by the submodules of elements of column degree `≥ s`, in filtration degree `s`
and total degree `n = s + t`, is the entry `E_r^{s,t}` of the spectral sequence of the opposite
bicomplex `K'`. -/
def pageEquivColumnPage (s t : ℤ) (n : ℕ) (hn : s + t = n) :
    K.totalColumnFiltration.page r s n ≃ₗ[R] K'.columnPage hr s t :=
  (K.totalColumnFiltration.spectralSequencePageXIsoOp (K.flipTotalIsoOp ε)
    K'.flip.monotone_rowFiltration (K.rowFiltration_flip_eq_opFiltration ε) hr s n (r + 1) rfl
    (-t - 2 * s) (by omega)).unop.toLinearEquiv

/-- **The differentials of the two column filtrations agree**: under
`HomologicalComplex₂.pageEquivColumnPage`, the differential `d_r : E_r^{s,t} ⟶ E_r^{s+r,t-r+1}` is
the differential `CochainComplex.SubmoduleFiltration.pageD` of the pages of almost cycles. -/
theorem columnPageD_pageEquivColumnPage {s t s₁ t₁ : ℤ} (hs : s + r = s₁)
    (ht : t - r + 1 = t₁) {n : ℕ} (hn : s + t = n) (x : K.totalColumnFiltration.page r s n) :
    (K'.columnPageD hr s t s₁ t₁).hom (K.pageEquivColumnPage ε hr s t n hn x) =
      K.pageEquivColumnPage ε hr s₁ t₁ (n + 1) (by push_cast; omega)
        (K.totalColumnFiltration.pageD r s s₁ hs n x) :=
  LinearMap.congr_fun (congrArg (fun f ↦ f.unop.hom)
    (K.totalColumnFiltration.spectralSequence_d_comp_spectralSequencePageXIsoOp_hom
      (K.flipTotalIsoOp ε) K'.flip.monotone_rowFiltration
      (K.rowFiltration_flip_eq_opFiltration ε) hr s n (r + 1) rfl (-t - 2 * s) (-t₁ - 2 * s₁) s₁ hs
      (by omega) (by push_cast; omega))) x

end PageEquiv

/-! ### Products -/

namespace Pairing

variable {K₁ K₂ K₀ : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ)}
  (P : Pairing K₁ K₂ K₀)
  {K₁' K₂' K₀' : HomologicalComplex₂ (ModuleCat.{v} R)ᵒᵖ (down ℕ) (down ℕ)}
  (ε₁ : K₁' ≅ (opFunctor _ _ _).obj (op K₁)) (ε₂ : K₂' ≅ (opFunctor _ _ _).obj (op K₂))
  (ε₀ : K₀' ≅ (opFunctor _ _ _).obj (op K₀))
  {r : ℤ} (hr : 1 ≤ r)

/-- **The product on page `r`**, `E_r^{s,t} × E_r^{s',t'} ⟶ E_r^{s+s',t+t'}`, of the
column-filtration spectral sequences of the opposite bicomplexes, induced by a pairing of
bicomplexes: the product `HomologicalComplex₂.Pairing.pageProduct` of the pages of almost cycles,
read on the entries of the spectral sequences. -/
def columnPageProduct {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'') (ht : t + t' = t'')
    {p q : ℕ} (hp : s + t = p) (hq : s' + t' = q) :
    K₁'.columnPage hr s t →ₗ[R] K₂'.columnPage hr s' t' →ₗ[R]
      K₀'.columnPage hr s'' t'' :=
  ((P.pageProduct r s s' s'' hs p q (p + q) rfl).compr₂
    (K₀.pageEquivColumnPage ε₀ hr s'' t'' (p + q) (by push_cast; omega)).toLinearMap).compl₁₂
    (K₁.pageEquivColumnPage ε₁ hr s t p hp).symm.toLinearMap
    (K₂.pageEquivColumnPage ε₂ hr s' t' q hq).symm.toLinearMap

/-- Under `HomologicalComplex₂.pageEquivColumnPage`, the product
`HomologicalComplex₂.Pairing.columnPageProduct` is the product
`HomologicalComplex₂.Pairing.pageProduct` of the pages of almost cycles. -/
@[simp]
theorem columnPageProduct_pageEquivColumnPage {s t s' t' s'' t'' : ℤ}
    (hs : s + s' = s'') (ht : t + t' = t'') {p q n : ℕ} (hp : s + t = p) (hq : s' + t' = q)
    (h : p + q = n) (x : K₁.totalColumnFiltration.page r s p)
    (y : K₂.totalColumnFiltration.page r s' q) :
    P.columnPageProduct ε₁ ε₂ ε₀ hr hs ht hp hq
        (K₁.pageEquivColumnPage ε₁ hr s t p hp x)
        (K₂.pageEquivColumnPage ε₂ hr s' t' q hq y) =
      K₀.pageEquivColumnPage ε₀ hr s'' t'' n (by omega)
        (P.pageProduct r s s' s'' hs p q n h x y) := by
  subst h
  simp [columnPageProduct]

/-- **Every differential is a derivation**: `d_r (x y) = d_r(x) y + (-1)^{s+t} x d_r(y)` for
`x ∈ E_r^{s,t}`. -/
theorem columnPageD_columnPageProduct {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'')
    (ht : t + t' = t'') {p q : ℕ} (hp : s + t = p) (hq : s' + t' = q)
    {s₁ t₁ s₁' t₁' s₁'' t₁'' : ℤ}
    (hs₁ : s + r = s₁) (ht₁ : t - r + 1 = t₁) (hs₁' : s' + r = s₁') (ht₁' : t' - r + 1 = t₁')
    (hs₁'' : s'' + r = s₁'') (ht₁'' : t'' - r + 1 = t₁'')
    (x : K₁'.columnPage hr s t) (y : K₂'.columnPage hr s' t') :
    (K₀'.columnPageD hr s'' t'' s₁'' t₁'').hom
        (P.columnPageProduct ε₁ ε₂ ε₀ hr hs ht hp hq x y) =
      P.columnPageProduct ε₁ ε₂ ε₀ hr (p := p + 1) (by omega) (by omega)
          (by push_cast; omega) hq ((K₁'.columnPageD hr s t s₁ t₁).hom x) y +
        (-1 : ℤ) ^ p • P.columnPageProduct ε₁ ε₂ ε₀ hr (q := q + 1) (by omega) (by omega) hp
          (by push_cast; omega) x ((K₂'.columnPageD hr s' t' s₁' t₁').hom y) := by
  -- Both products are computed on the pages of almost cycles, in total degree `p + q + 1`.
  obtain ⟨x, rfl⟩ := (K₁.pageEquivColumnPage ε₁ hr s t p hp).surjective x
  obtain ⟨y, rfl⟩ := (K₂.pageEquivColumnPage ε₂ hr s' t' q hq).surjective y
  rw [columnPageD_pageEquivColumnPage _ _ _ hs₁ ht₁,
    columnPageD_pageEquivColumnPage _ _ _ hs₁' ht₁',
    P.columnPageProduct_pageEquivColumnPage ε₁ ε₂ ε₀ hr hs ht hp hq rfl,
    columnPageD_pageEquivColumnPage _ _ _ hs₁'' ht₁'',
    P.pageD_pageProduct hs₁ hs₁' hs hs₁'',
    P.columnPageProduct_pageEquivColumnPage ε₁ ε₂ ε₀ hr (n := p + q + 1) _ _ _ _ (by omega),
    P.columnPageProduct_pageEquivColumnPage ε₁ ε₂ ε₀ hr (n := p + q + 1) _ _ _ _ (by omega),
    map_add, map_zsmul]

end Pairing

end HomologicalComplex₂
