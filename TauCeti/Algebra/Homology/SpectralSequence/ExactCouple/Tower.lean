/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage
import TauCeti.CategoryTheory.Abelian.ImageSubobject
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The cycle and boundary towers of an exact couple

Let `X` be an exact couple `D → D → E → D` in an abelian category, graded by an abelian group, with
maps `i`, `j`, `k` of degrees `a`, `b`, `c`. Every page of its spectral sequence
(`TauCeti.ExactCouple.spectralSequence`) is a subquotient `Z_r / B_r` of the first page `E`. This
file computes these subobjects from the composites `iⁿ` (`TauCeti.ExactCouple.iPow`):

* `Z_{n+1}` at `y` is the preimage under `k : E y ⟶ D (y + c)` of the image of `iⁿ`;
* `B_{n+1}` at `y` is the image under `j : D (y - b) ⟶ E y` of the kernel of `iⁿ`.

For the cohomological degrees `a = (-1, 1)`, `b = (0, 0)`, `c = (1, 0)` this reads
`Z_{n+1} = k⁻¹ (im (iⁿ : D^{s+n+1,t-n} ⟶ D^{s+1,t}))` and
`B_{n+1} = j (ker (iⁿ : D^{s,t} ⟶ D^{s-n,t+n}))` at `(s, t)`.

Passing to the meet of the images and the join of the kernels gives the infinite cycles and
boundaries, hence the limit page. We also describe the differential of the page `n + 1`: it sends
the class of `x` with `k x = iⁿ u` to the class of `j u`.

The proof presents the object `E y` of the `n`-th derived couple as a subquotient of `E y`
(`TauCeti.ExactCouple.iteratePresentation`), and the object `D y` as the image of `iⁿ`
(`TauCeti.ExactCouple.iterateDι`, `TauCeti.ExactCouple.toIterateD`), by induction on `n`.

As in `TauCeti.ExactCouple`, maps take as argument a proof of the equation between their source and
target indices. The objects of `X.iterate 0` and `X.iterate (n + 1)` are, by definition, those of
`X` and of the derived couple of `X.iterate n` (`TauCeti.ExactCouple.iterate_zero_E`,
`TauCeti.ExactCouple.iterate_succ`), and those of the pages are the objects `E` of the iterated
derived couples (`TauCeti.ExactCouple.spectralSequence_page_X`). Several proofs are therefore
composed as terms, which are checked up to these definitional equalities; the inductive steps are
first stated for a single couple, where no such identification is needed.

## Main declarations

* `TauCeti.ExactCouple.iPow`: the composites `iⁿ`.
* `TauCeti.ExactCouple.imageSubobject_iPow`: the object `D y` of the `n`-th derived couple is the
  image of `iⁿ`.
* `TauCeti.ExactCouple.iteratePresentation`: the object `E y` of the `n`-th derived couple as a
  subquotient of `E y`.
* `TauCeti.ExactCouple.spectralSequence_cyclesSubobject`,
  `TauCeti.ExactCouple.spectralSequence_boundariesSubobject`: the cycle and boundary towers.
* `TauCeti.ExactCouple.hasLimitPageAt_spectralSequence`,
  `TauCeti.ExactCouple.spectralSequence_infiniteCycles`,
  `TauCeti.ExactCouple.spectralSequence_infiniteBoundaries`: the limit page.
* `TauCeti.ExactCouple.π_comp_spectralSequence_page_d`: the differentials.

## References

* [Stacks, Tag 011T](https://stacks.math.columbia.edu/tag/011T), Lemma 12.21.4 and the remark
  after it.
* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), 1855–1878, Definition 3.3 and Lemma 3.4.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory Category Limits Preadditive

universe v u

namespace ExactCouple

variable {C : Type u} [Category.{v} C]

section Power

variable [HasZeroMorphisms C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (X : ExactCouple C a b c)

/-- The `n`-fold composite `iⁿ : D x ⟶ D y` of the maps `i` of an exact couple, of degree
`n • a`. -/
def iPow : (n : ℕ) → ⦃x y : κ⦄ → (h : x + n • a = y) → (X.D x ⟶ X.D y)
  | 0, _, _, h => eqToHom (congrArg X.D (by simpa using h))
  | n + 1, _, y, h =>
    iPow n (show _ + n • a = y - a by rw [← h, succ_nsmul]; abel) ≫ X.i (sub_add_cancel y a)

@[simp]
lemma iPow_zero ⦃x y : κ⦄ (h : x + 0 • a = y) :
    X.iPow 0 h = eqToHom (congrArg X.D (by simpa using h)) :=
  (rfl)

/-- `iⁿ⁺¹` is `iⁿ` followed by `i`. -/
@[reassoc]
lemma iPow_succ (n : ℕ) ⦃x y z : κ⦄ (hxz : x + (n + 1) • a = z) (hxy : x + n • a = y)
    (hyz : y + a = z) : X.iPow (n + 1) hxz = X.iPow n hxy ≫ X.i hyz := by
  obtain rfl : y = z - a := eq_sub_of_add_eq hyz
  rfl

@[simp]
lemma iPow_one ⦃x y : κ⦄ (h : x + 1 • a = y) : X.iPow 1 h = X.i (by simpa using h) := by
  rw [X.iPow_succ 0 h (y := x) (by simp) (by simpa using h)]
  simp

/-- `iᵐ⁺ⁿ` is `iᵐ` followed by `iⁿ`. -/
@[reassoc]
lemma iPow_add (m n : ℕ) ⦃x y z : κ⦄ (hxz : x + (m + n) • a = z) (hxy : x + m • a = y)
    (hyz : y + n • a = z) : X.iPow (m + n) hxz = X.iPow m hxy ≫ X.iPow n hyz := by
  induction n generalizing z with
  | zero =>
    obtain rfl : y = z := by simpa using hyz
    simp
  | succ n ih =>
    have hy : y + n • a = z - a := by rw [← hyz, succ_nsmul]; abel
    have hx : x + (m + n) • a = z - a := by rw [← hy, ← hxy, add_nsmul]; abel
    rw [X.iPow_succ n hyz hy (sub_add_cancel z a), ← reassoc_of% ih hx hy]
    exact X.iPow_succ (m + n) hxz hx (sub_add_cancel z a)

end Power

section Abelian

variable [Abelian C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (X : ExactCouple C a b c)

/-! ### The objects `D` of the iterated derived couples -/

/-- The inclusion into `D y` of the object `D y` of the `n`-th derived couple. -/
def iterateDι : (n : ℕ) → (y : κ) → ((X.iterate n).D y ⟶ X.D y)
  | 0, y => 𝟙 (X.D y)
  | n + 1, y => (X.iterate n).derivedDι y ≫ iterateDι n y

@[simp]
lemma iterateDι_zero (y : κ) : X.iterateDι 0 y = 𝟙 (X.D y) :=
  (rfl)

/-- The inclusion for the `(n + 1)`-st derived couple is that of the derived couple of the `n`-th
one, followed by the inclusion for the `n`-th one. -/
lemma iterateDι_succ (n : ℕ) (y : κ) :
    X.iterateDι (n + 1) y = (X.iterate n).derivedDι y ≫ X.iterateDι n y :=
  (rfl)

instance (n : ℕ) (y : κ) : Mono (X.iterateDι n y) := by
  induction n with
  | zero => exact inferInstanceAs (Mono (𝟙 (X.D y)))
  | succ n ih => exact mono_comp ((X.iterate n).derivedDι y) (X.iterateDι n y)

/-- The map `i` of the iterated derived couples is the restriction of `i`. -/
@[reassoc (attr := simp)]
lemma iterate_i_comp_iterateDι (n : ℕ) ⦃x y : κ⦄ (h : x + a = y) :
    (X.iterate n).i h ≫ X.iterateDι n y = X.iterateDι n x ≫ X.i h := by
  induction n with
  | zero => exact (comp_id _).trans (id_comp _).symm
  | succ n ih =>
    exact ((X.iterate n).derivedI_ι_assoc h _).trans
      ((congrArg (_ ≫ ·) ih).trans (assoc _ _ _).symm)

/-- The corestriction of `iⁿ : D x ⟶ D y` to the object `D y` of the `n`-th derived couple. -/
def toIterateD : (n : ℕ) → ⦃x y : κ⦄ → (h : x + n • a = y) → (X.D x ⟶ (X.iterate n).D y)
  | 0, _, _, h => eqToHom (congrArg X.D (by simpa using h))
  | n + 1, _, y, h =>
    toIterateD n (show _ + n • a = y - a by rw [← h, succ_nsmul]; abel) ≫
      (X.iterate n).toDerivedD (sub_add_cancel y a)

/-- The corestriction of `iⁿ⁺¹` is that of `iⁿ` followed by that of the map `i` of the `n`-th
derived couple. -/
lemma toIterateD_succ (n : ℕ) ⦃x y z : κ⦄ (hxz : x + (n + 1) • a = z) (hxy : x + n • a = y)
    (hyz : y + a = z) :
    X.toIterateD (n + 1) hxz = X.toIterateD n hxy ≫ (X.iterate n).toDerivedD hyz := by
  obtain rfl : y = z - a := eq_sub_of_add_eq hyz
  rfl

instance (n : ℕ) ⦃x y : κ⦄ (h : x + n • a = y) : Epi (X.toIterateD n h) := by
  induction n generalizing y with
  | zero => exact inferInstanceAs (Epi (eqToHom (congrArg X.D (by simpa using h))))
  | succ n ih =>
    have := ih (show x + n • a = y - a by rw [← h, succ_nsmul]; abel)
    exact epi_comp (X.toIterateD n _) ((X.iterate n).toDerivedD (sub_add_cancel y a))

/-- The object `D y` of the `n`-th derived couple is the image of `iⁿ : D x ⟶ D y`. -/
@[reassoc (attr := simp)]
lemma toIterateD_comp_iterateDι (n : ℕ) ⦃x y : κ⦄ (h : x + n • a = y) :
    X.toIterateD n h ≫ X.iterateDι n y = X.iPow n h := by
  induction n generalizing y with
  | zero => exact comp_id _
  | succ n ih =>
    have hx : x + n • a = y - a := by rw [← h, succ_nsmul]; abel
    rw [X.iPow_succ n h hx (sub_add_cancel y a), ← ih hx, assoc, ← iterate_i_comp_iterateDι,
      ← (X.iterate n).toDerivedD_ι_assoc]
    exact assoc _ _ _

/-- The image of `iⁿ : D x ⟶ D y` is the object `D y` of the `n`-th derived couple. -/
lemma imageSubobject_iPow (n : ℕ) ⦃x y : κ⦄ (h : x + n • a = y) :
    imageSubobject (X.iPow n h) = Subobject.mk (X.iterateDι n y) := by
  rw [← X.toIterateD_comp_iterateDι n h, imageSubobject_comp_eq_of_epi, imageSubobject_mono]

/-- The images of the composites `iⁿ` ending at `D y` decrease with `n`. -/
lemma imageSubobject_iPow_anti {m n : ℕ} (hmn : m ≤ n) ⦃w x y : κ⦄ (hw : w + n • a = y)
    (hx : x + m • a = y) : imageSubobject (X.iPow n hw) ≤ imageSubobject (X.iPow m hx) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [X.iPow_add l m hw (show w + l • a = x by
    rw [← add_left_inj (m • a), hx, ← hw, add_nsmul, add_assoc]) hx]
  exact imageSubobject_comp_le _ _

/-- The kernels of the composites `iⁿ` starting at `D x` increase with `n`. -/
lemma kernelSubobject_iPow_mono {m n : ℕ} (hmn : m ≤ n) ⦃x y z : κ⦄ (hy : x + m • a = y)
    (hz : x + n • a = z) : kernelSubobject (X.iPow m hy) ≤ kernelSubobject (X.iPow n hz) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [X.iPow_add m l hz hy (by rw [← hy, ← hz, add_nsmul, add_assoc])]
  exact kernelSubobject_comp_le _ _

/-! ### The objects `E` of the iterated derived couples as subquotients -/

/-- The presentation of the object `E y` of the `n`-th derived couple as a subquotient of `E y`. -/
def iteratePresentation (y : κ) :
    (n : ℕ) → SubquotientPresentation (X.E y) ((X.iterate n).E y)
  | 0 => SubquotientPresentation.refl _
  | n + 1 => (iteratePresentation y n).trans ((X.iterate n).shortComplex y).homologyPresentation

@[simp]
lemma iteratePresentation_zero (y : κ) :
    X.iteratePresentation y 0 = SubquotientPresentation.refl _ :=
  (rfl)

/-- The presentation for the `(n + 1)`-st derived couple is that of the homology of the `n`-th one,
taken inside the presentation for the `n`-th one. -/
lemma iteratePresentation_succ (y : κ) (n : ℕ) :
    X.iteratePresentation y (n + 1) =
      (X.iteratePresentation y n).trans ((X.iterate n).shortComplex y).homologyPresentation :=
  (rfl)

end Abelian

/-! ### One step of the towers

The next lemmas pass from an exact couple `Y` to its derived couple. They are applied below to the
iterated derived couples of `X`, for which `A = X.E y`. -/

section Step

variable [Abelian C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (Y : ExactCouple C a b c)
  {A D : C} {y z : κ} (P : SubquotientPresentation A (Y.E y))

/-- If the map `k` of `Y`, followed by `ι`, is induced by a morphism `A ⟶ D`, so is the map `k` of
the derived couple, followed by the inclusion and `ι`. -/
private lemma trans_π_comp_derivedK (h : y + c = z) {k : A ⟶ D} {ι : Y.D z ⟶ D}
    (hk : P.π ≫ Y.k h ≫ ι = P.Z.arrow ≫ k) :
    (P.trans (Y.shortComplex y).homologyPresentation).π ≫ Y.derivedK h ≫ Y.derivedDι z ≫ ι =
      (P.trans (Y.shortComplex y).homologyPresentation).Z.arrow ≫ k := by
  rw [ShortComplex.π_trans_homologyPresentation (Y.shortComplex y) P, assoc,
    Y.homologyπ_derivedK_ι_assoc h ι,
    ShortComplex.liftCycles_i_assoc, assoc, hk, Subobject.ofLE_arrow_assoc]

/-- If `j ∘ ε` is induced by a morphism `D ⟶ A` with values in `P.Z`, so is the corresponding
composite for the derived couple. -/
private lemma exists_comp_trans_π_eq {b' : κ} (hb : b' + a = b) {w x : κ} (hwx : w + a = x)
    (hxy : x + b' = y) (hwy : w + b = y) {j : D ⟶ A} {ε : D ⟶ Y.D w}
    (hj : ∃ v : D ⟶ P.Z, v ≫ P.Z.arrow = j ∧ v ≫ P.π = ε ≫ Y.j hwy) :
    ∃ v : D ⟶ (P.trans (Y.shortComplex y).homologyPresentation).Z,
      v ≫ (P.trans (Y.shortComplex y).homologyPresentation).Z.arrow = j ∧
        v ≫ (P.trans (Y.shortComplex y).homologyPresentation).π =
          (ε ≫ Y.toDerivedD hwx) ≫ Y.derivedJ hb hxy := by
  obtain ⟨v, hv, hvπ⟩ := hj
  have hfac : (P.trans (Y.shortComplex y).homologyPresentation).Z.Factors (v ≫ P.Z.arrow) := by
    rw [SubquotientPresentation.trans_Z, P.factors_preimage_iff, hvπ]
    exact kernelSubobject_factors _ _ (by rw [assoc, Y.j_comp_shortComplex_g, comp_zero])
  refine ⟨Subobject.factorThru _ _ hfac, (Subobject.factorThru_arrow _ _ _).trans hv, ?_⟩
  have hv' : Subobject.factorThru _ _ hfac ≫ Subobject.ofLE _ _ (P.trans_Z_le _) = v := by
    simp [← cancel_mono P.Z.arrow]
  rw [ShortComplex.π_trans_homologyPresentation (Y.shortComplex y) P, assoc,
    Y.toDerivedD_comp_derivedJ hb hwx hxy hwy, ShortComplex.comp_liftCycles_assoc,
    ShortComplex.comp_liftCycles_assoc]
  simp only [reassoc_of% hv', hvπ]

/-- The cycle step: if `P.Z` is the preimage of `Y.D z`, then the cycles of `d` correspond to the
preimage of the object `D' z` of the derived couple. -/
private lemma preimage_kernelSubobject_shortComplex_g (h : y + c = z) {k : A ⟶ D} {ι : Y.D z ⟶ D}
    [Mono ι] (hk : P.π ≫ Y.k h ≫ ι = P.Z.arrow ≫ k)
    (hZ : P.Z = (Subobject.pullback k).obj (Subobject.mk ι)) :
    P.preimage (kernelSubobject (Y.shortComplex y).g) =
      (Subobject.pullback k).obj (Subobject.mk (Y.derivedDι z ≫ ι)) := by
  set W := (Subobject.pullback k).obj (Subobject.mk (Y.derivedDι z ≫ ι)) with hW
  have hWf : (Subobject.mk (Y.derivedDι z ≫ ι)).Factors (W.arrow ≫ k) := by
    rw [← pullback_factors_iff]
    exact Subobject.factors_self W
  have hWZ : W ≤ P.Z := by
    rw [hZ, hW]
    exact (Subobject.pullback k).monotone (Subobject.mk_le_mk_of_comm (Y.derivedDι z) rfl)
  refine le_antisymm ?_ ?_
  · refine Subobject.le_of_factors ((pullback_factors_iff _ _ _).2 ?_)
    exact (trans_π_comp_derivedK Y P h hk).symm ▸ (Subobject.mk_factors_iff _ _).2
      ⟨_, assoc _ _ _⟩
  · refine Subobject.le_of_factors ?_
    rw [← Subobject.ofLE_arrow hWZ, P.factors_preimage_iff]
    refine kernelSubobject_factors _ _ ?_
    obtain ⟨w, hw⟩ : ∃ w, w ≫ Y.derivedDι z ≫ ι = W.arrow ≫ k :=
      (Subobject.mk_factors_iff _ _).1 hWf
    have hw' : Subobject.ofLE W P.Z hWZ ≫ P.π ≫ Y.k h = w ≫ Y.derivedDι z := by
      rw [← cancel_mono ι, assoc, assoc, hk, Subobject.ofLE_arrow_assoc, assoc, hw]
    have hd : (Y.shortComplex y).g = Y.k h ≫ Y.j (by rw [← h, add_assoc]) := Y.d_eq _ h _
    rw [assoc, hd, reassoc_of% hw', derivedDι_comp_j, comp_zero]

/-- The boundary step: if `P.B` is the image of the kernel of `ε`, then the boundaries of `d`
correspond to the image of the kernel of `i ∘ ε`. -/
private lemma preimage_imageSubobject_shortComplex_f {w x : κ} (hwy : w + b = y)
    (hwx : w + a = x) {j : D ⟶ A} {ε : D ⟶ Y.D w} [Epi ε]
    (hj : ∃ v : D ⟶ P.Z, v ≫ P.Z.arrow = j ∧ v ≫ P.π = ε ≫ Y.j hwy)
    (hB : P.B = (Subobject.exists j).obj (kernelSubobject ε)) :
    P.preimage (imageSubobject (Y.shortComplex y).f) =
      (Subobject.exists j).obj (kernelSubobject (ε ≫ Y.i hwx)) := by
  obtain ⟨v, hv, hvπ⟩ := hj
  have hyw : y - (c + b) + c = w := by rw [← hwy]; abel
  have hd : (Y.shortComplex y).f = Y.k hyw ≫ Y.j hwy := Y.d_eq _ hyw hwy
  refine le_antisymm (Subobject.le_of_factors ?_) (Subobject.exists_le_of_factors ?_)
  · -- An element `x` of `P.Z` whose class is `d(e)` is `j(u)` up to an element of `P.B`, where
    -- `ε(u) = k(e)`, hence `i(ε(u)) = 0`.
    set x := Subobject.ofLE _ _ (P.preimage_le_Z (imageSubobject (Y.shortComplex y).f)) with hx
    have hxπ : (imageSubobject (Y.shortComplex y).f).Factors (x ≫ P.π) := by
      rw [← P.factors_preimage_iff, hx, Subobject.ofLE_arrow]
      exact Subobject.factors_self _
    obtain ⟨A₁, π₁, _, e, he⟩ := (imageSubobject_factors_iff_up_to_refinements _ _).1 hxπ
    obtain ⟨A₂, π₂, _, u, hu⟩ := surjective_up_to_refinements_of_epi ε (e ≫ Y.k hyw)
    have hker : kernelSubobject ε ≤ kernelSubobject (ε ≫ Y.i hwx) := kernelSubobject_comp_le _ _
    have hB' : P.B.Factors (((π₂ ≫ π₁) ≫ x - u ≫ v) ≫ P.Z.arrow) := by
      rw [P.factors_B_iff, sub_comp, assoc, assoc, assoc, he, hd, hvπ, reassoc_of% hu, sub_self]
    rw [hB] at hB'
    have hB'' := Subobject.factors_of_le _ ((Subobject.exists j).monotone hker) hB'
    have hu' : ((Subobject.exists j).obj (kernelSubobject (ε ≫ Y.i hwx))).Factors (u ≫ j) := by
      have : (kernelSubobject (ε ≫ Y.i hwx)).Factors u :=
        kernelSubobject_factors _ _ (by rw [← reassoc_of% hu, Y.k_comp_i, comp_zero, comp_zero])
      rw [← Subobject.factorThru_arrow _ _ this, assoc]
      exact Subobject.factors_of_factors_right _ (Subobject.factors_of_exists_le le_rfl)
    rw [← Subobject.factors_epi_comp_iff _ (π₂ ≫ π₁)]
    have := Subobject.factors_add _ _ hB'' hu'
    simpa [sub_comp, hv, hx] using this
  · -- If `i(ε(u)) = 0`, then `ε(u)` is `k(e)`, so the class `j(ε(u))` of `j(u)` is `d(e)`.
    rw [← hv, ← assoc, P.factors_preimage_iff, assoc, hvπ,
      imageSubobject_factors_iff_up_to_refinements]
    obtain ⟨A', π, _, e, he⟩ := (Y.exact_ki hyw hwx).exact_up_to_refinements
      ((kernelSubobject (ε ≫ Y.i hwx)).arrow ≫ ε) (by simp)
    exact ⟨A', π, inferInstance, e, by rw [hd, ← reassoc_of% he]⟩

end Step

section Abelian

variable [Abelian C] {κ : Type*} [AddCommGroup κ] {a b c : κ} (X : ExactCouple C a b c)

/-- The map `k` of the `n`-th derived couple is induced by `k`. -/
@[reassoc]
lemma iteratePresentation_π_comp_k (n : ℕ) ⦃y z : κ⦄ (h : y + c = z) :
    (X.iteratePresentation y n).π ≫ (X.iterate n).k h ≫ X.iterateDι n z =
      (X.iteratePresentation y n).Z.arrow ≫ X.k h := by
  induction n with
  | zero =>
    exact (congrArg ((SubquotientPresentation.refl (X.E y)).π ≫ ·) (comp_id (X.k h))).trans
      (congrArg (· ≫ X.k h) SubquotientPresentation.π_refl)
  | succ n ih => exact trans_π_comp_derivedK _ _ h ih

/-- The map `j : D x ⟶ E y` takes values in the cycles of every derived couple, and induces the
map `j` of the `n`-th derived couple: for `z = x + n • a`, the class of `j(u)` is the image of
`iⁿ(u)` under `j : D z ⟶ E y`. -/
lemma exists_comp_iteratePresentation_π_eq (n : ℕ) ⦃x y z : κ⦄ (h : x + b = y)
    (hxz : x + n • a = z) (hzy : z + (b - n • a) = y) :
    ∃ v : X.D x ⟶ (X.iteratePresentation y n).Z,
      v ≫ (X.iteratePresentation y n).Z.arrow = X.j h ∧
        v ≫ (X.iteratePresentation y n).π = X.toIterateD n hxz ≫ (X.iterate n).j hzy := by
  induction n generalizing z with
  | zero =>
    obtain rfl : x = z := by simpa using hxz
    have hf : (SubquotientPresentation.refl (X.E y)).Z.Factors (X.j h) := by
      rw [SubquotientPresentation.refl_Z]
      exact Subobject.top_factors _
    refine ⟨_, Subobject.factorThru_arrow _ _ hf, ?_⟩
    exact (congrArg (_ ≫ ·) SubquotientPresentation.π_refl).trans
      ((Subobject.factorThru_arrow _ _ hf).trans (id_comp _).symm)
  | succ n ih =>
    have hx : x + n • a = z - a := by rw [← hxz, succ_nsmul]; abel
    have hy : z - a + (b - n • a) = y := by rw [← hx, ← h]; abel
    rw [X.toIterateD_succ n hxz hx (sub_add_cancel z a)]
    exact exists_comp_trans_π_eq _ _ _ (sub_add_cancel z a) hzy hy (ih hx hy)

/-- The larger subobject of the presentation of the object `E y` of the `n`-th derived couple is
the preimage under `k : E y ⟶ D z` of the image of `iⁿ : D w ⟶ D z`. -/
lemma iteratePresentation_Z (n : ℕ) ⦃w y z : κ⦄ (h : y + c = z) (hw : w + n • a = z) :
    (X.iteratePresentation y n).Z =
      (Subobject.pullback (X.k h)).obj (imageSubobject (X.iPow n hw)) := by
  rw [imageSubobject_iPow]
  -- The induction concerns the object `D z` of the derived couple, which does not involve `w`.
  clear hw
  induction n with
  | zero =>
    have : Subobject.mk (X.iterateDι 0 z) = ⊤ := Subobject.mk_eq_top_of_isIso (𝟙 (X.D z))
    rw [this, Subobject.pullback_top, iteratePresentation_zero]
    exact SubquotientPresentation.refl_Z
  | succ n ih =>
    exact preimage_kernelSubobject_shortComplex_g _ _ h (X.iteratePresentation_π_comp_k n h) ih

/-- The smaller subobject of the presentation of the object `E y` of the `n`-th derived couple is
the image under `j : D x ⟶ E y` of the kernel of `iⁿ : D x ⟶ D z`. -/
lemma iteratePresentation_B (n : ℕ) ⦃x y z : κ⦄ (h : x + b = y) (hz : x + n • a = z) :
    (X.iteratePresentation y n).B =
      (Subobject.exists (X.j h)).obj (kernelSubobject (X.iPow n hz)) := by
  induction n generalizing z with
  | zero =>
    have : (Subobject.exists (X.j h)).obj (kernelSubobject (X.iPow 0 hz)) = ⊥ := by
      have : Mono (X.iPow 0 hz) := by
        rw [iPow_zero]
        infer_instance
      have h₀ : (kernelSubobject (X.iPow 0 hz)).arrow = 0 := by
        rw [← cancel_mono (X.iPow 0 hz), kernelSubobject_arrow_comp, zero_comp]
      rw [Subobject.exists_eq_imageSubobject, h₀, zero_comp, imageSubobject_zero]
    rw [this, iteratePresentation_zero]
    exact SubquotientPresentation.refl_B
  | succ n ih =>
    have hy : x + n • a + (b - n • a) = y := by rw [← h]; abel
    have hxz : x + n • a + a = z := by rw [← hz, succ_nsmul, add_assoc]
    have hB := ih rfl
    rw [← toIterateD_comp_iterateDι, kernelSubobject_comp_mono] at hB
    rw [X.iPow_succ n hz rfl hxz, ← toIterateD_comp_iterateDι, assoc, ← iterate_i_comp_iterateDι,
      ← assoc, kernelSubobject_comp_mono]
    exact preimage_imageSubobject_shortComplex_f _ _ hy hxz
      (X.exists_comp_iteratePresentation_π_eq n h rfl hy) hB

/-- The differential of the `n`-th derived couple sends the class of `x` with `k x = iⁿ u` to the
class of `j u`. -/
lemma iteratePresentation_π_comp_d (n : ℕ) ⦃w y y' z : κ⦄ (h : y + c = z) (hw : w + n • a = z)
    (hwy : w + b = y') (hd : y + c + (b - n • a) = y') {T : C}
    (x : T ⟶ (X.iteratePresentation y n).Z) (x' : T ⟶ (X.iteratePresentation y' n).Z)
    (u : T ⟶ X.D w)
    (hxu : x ≫ (X.iteratePresentation y n).Z.arrow ≫ X.k h = u ≫ X.iPow n hw)
    (hx' : x' ≫ (X.iteratePresentation y' n).Z.arrow = u ≫ X.j hwy) :
    x ≫ (X.iteratePresentation y n).π ≫ (X.iterate n).d hd =
      x' ≫ (X.iteratePresentation y' n).π := by
  have hzy : z + (b - n • a) = y' := by rw [← hd, h]
  have hk : x ≫ (X.iteratePresentation y n).π ≫ (X.iterate n).k h = u ≫ X.toIterateD n hw := by
    rw [← cancel_mono (X.iterateDι n z), assoc, assoc, iteratePresentation_π_comp_k, hxu, assoc,
      toIterateD_comp_iterateDι]
  obtain ⟨v, hv, hvπ⟩ := X.exists_comp_iteratePresentation_π_eq n hwy hw hzy
  obtain rfl : x' = u ≫ v := by
    rw [← cancel_mono (X.iteratePresentation y' n).Z.arrow, hx', assoc, hv]
  rw [(X.iterate n).d_eq hd h hzy, reassoc_of% hk, assoc, hvπ]

/-- The isomorphism `TauCeti.ExactCouple.eComplexHomologyIso` identifies the presentation of the
homology of `TauCeti.ExactCouple.eComplex` inside `E y` with that of the homology of
`TauCeti.ExactCouple.shortComplex`. -/
lemma homologyPresentation_mapIso_eComplexHomologyIso (v : κ) (hv : c + b = v) (y : κ) :
    ((X.eComplex v hv).sc y).homologyPresentation.mapIso (X.eComplexHomologyIso v hv y) =
      (X.shortComplex y).homologyPresentation := by
  have hrel₁ : (ComplexShape.up' v).Rel (y - (c + b)) y := by
    rw [← hv]; exact sub_add_cancel y (c + b)
  have hrel₂ : (ComplexShape.up' v).Rel y (y + (c + b)) := by rw [← hv]; rfl
  -- The objects of `eComplex` are the `X.E _` by definition (`eComplex_X`), so each `rfl` below
  -- compares two copies of `X.d`.
  refine ShortComplex.homologyPresentation_mapIso_eq _ _ _ ?_ ?_ fun _ ↦
    X.homologyπ_comp_eComplexHomologyIso_hom v hv y
  · refine ((X.eComplex v hv).image_to_eq_image hrel₁).trans ?_
    rw [X.eComplex_d v hv hrel₁ (by abel)]
    rfl
  · refine ((X.eComplex v hv).kernel_from_eq_kernel hrel₂).trans ?_
    rw [X.eComplex_d v hv hrel₂ (add_assoc y c b)]
    rfl

/-- Transport of `TauCeti.ExactCouple.iteratePresentation` along an equality of the number of
derivations. -/
private lemma iteratePresentation_mapIso_eqToIso (y : κ) ⦃m n : ℕ⦄ (h : m = n) :
    (X.iteratePresentation y m).mapIso (eqToIso (by rw [h])) = X.iteratePresentation y n := by
  subst h
  exact SubquotientPresentation.mapIso_refl _

/-- The presentation of the object at `y` on the page `r` of the spectral sequence of an exact
couple is that of the object `E y` of the `(r - 1)`-th derived couple. -/
lemma spectralSequence_pagePresentation (y : κ) (r : ℤ) (hr : 1 ≤ r) :
    X.spectralSequence.pagePresentation y r hr = X.iteratePresentation y (r - 1).toNat := by
  induction r, hr using Int.leInduction with
  | base => exact SpectralSequence.pagePresentation_self _ _
  | succ r hr ih =>
    rw [SpectralSequence.pagePresentation_add_one _ _ _ hr, ih]
    set n := (r - 1).toNat with hn
    have hn' : n + 1 = (r + 1 - 1).toNat := by lia
    have hv : c + (b - n • a) = c + b - (r - 1) • a := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ r - 1 by lia), natCast_zsmul, ← hn]
      abel
    exact (SubquotientPresentation.mapIso_trans _ _ _).symm.trans <|
      (congrArg (SubquotientPresentation.mapIso · _) <|
        (SubquotientPresentation.trans_mapIso _ _ _).symm.trans <|
          congrArg (X.iteratePresentation y n).trans <|
            (X.iterate n).homologyPresentation_mapIso_eComplexHomologyIso _ hv y).trans <|
      X.iteratePresentation_mapIso_eqToIso y hn'

/-! ### The towers of the spectral sequence -/

/-- **The cycle tower of an exact couple.** On the page `r = n + 1`, the cycles `Z_{n+1}` at `y`
are the preimage under `k : E y ⟶ D z` of the image of `iⁿ : D w ⟶ D z`. -/
theorem spectralSequence_cyclesSubobject ⦃r : ℤ⦄ ⦃n : ℕ⦄ (hn : n + 1 = r) ⦃w y z : κ⦄
    (h : y + c = z) (hw : w + n • a = z) :
    X.spectralSequence.cyclesSubobject y r =
      (Subobject.pullback (X.k h)).obj (imageSubobject (X.iPow n hw)) := by
  obtain rfl : (r - 1).toNat = n := by lia
  exact (SpectralSequence.pagePresentation_Z _ _ _ _).symm.trans <| (congrArg (·.Z)
    (X.spectralSequence_pagePresentation y r (by lia))).trans (X.iteratePresentation_Z _ h hw)

/-- **The boundary tower of an exact couple.** On the page `r = n + 1`, the boundaries `B_{n+1}` at
`y` are the image under `j : D x ⟶ E y` of the kernel of `iⁿ : D x ⟶ D z`. -/
theorem spectralSequence_boundariesSubobject ⦃r : ℤ⦄ ⦃n : ℕ⦄ (hn : n + 1 = r) ⦃x y z : κ⦄
    (h : x + b = y) (hz : x + n • a = z) :
    X.spectralSequence.boundariesSubobject y r =
      (Subobject.exists (X.j h)).obj (kernelSubobject (X.iPow n hz)) := by
  obtain rfl : (r - 1).toNat = n := by lia
  exact (SpectralSequence.pagePresentation_B _ _ _ _).symm.trans <| (congrArg (·.B)
    (X.spectralSequence_pagePresentation y r (by lia))).trans (X.iteratePresentation_B _ h hz)

/-- The meet of the images of the composites `iⁿ` ending at `D z`, pulled back along
`k : E y ⟶ D z`, is the meet of the cycle tower at `y`. -/
theorem isGLB_spectralSequence_cyclesSubobject ⦃y z : κ⦄ (h : y + c = z)
    {S : Subobject (X.D z)}
    (hS : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) S) :
    IsGLB (Set.range fun r : {r : ℤ // 1 ≤ r} ↦
        X.spectralSequence.cyclesSubobject y r.val r.property)
      ((Subobject.pullback (X.k h)).obj S) := by
  have hrange : (Set.range fun r : {r : ℤ // 1 ≤ r} ↦
      X.spectralSequence.cyclesSubobject y r.val r.property) =
      (Subobject.pullback (X.k h)).obj '' Set.range fun n : ℕ ↦
        imageSubobject (X.iPow n (sub_add_cancel z (n • a))) := by
    rw [← Set.range_comp]
    ext S
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      exact ⟨(r - 1).toNat, (X.spectralSequence_cyclesSubobject (by lia) h _).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n + 1, by lia⟩, X.spectralSequence_cyclesSubobject rfl h _⟩
  exact hrange ▸ (Subobject.existsPullbackAdj (X.k h)).gc.isGLB_u_image hS

/-- The join of the kernels of the composites `iⁿ` starting at `D x`, mapped along
`j : D x ⟶ E y`, is the join of the boundary tower at `y`. -/
theorem isLUB_spectralSequence_boundariesSubobject ⦃x y : κ⦄ (h : x + b = y)
    {S : Subobject (X.D x)}
    (hS : IsLUB (Set.range fun n : ℕ ↦ kernelSubobject (X.iPow n (rfl : x + n • a = _))) S) :
    IsLUB (Set.range fun r : {r : ℤ // 1 ≤ r} ↦
        X.spectralSequence.boundariesSubobject y r.val r.property)
      ((Subobject.exists (X.j h)).obj S) := by
  have hrange : (Set.range fun r : {r : ℤ // 1 ≤ r} ↦
      X.spectralSequence.boundariesSubobject y r.val r.property) =
      (Subobject.exists (X.j h)).obj '' Set.range fun n : ℕ ↦
        kernelSubobject (X.iPow n (rfl : x + n • a = _)) := by
    rw [← Set.range_comp]
    ext S
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      exact ⟨(r - 1).toNat, (X.spectralSequence_boundariesSubobject (by lia) h _).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n + 1, by lia⟩, X.spectralSequence_boundariesSubobject rfl h _⟩
  exact hrange ▸ (Subobject.existsPullbackAdj (X.j h)).gc.isLUB_l_image hS

/-- If the images of the composites `iⁿ` ending at `D (y + c)` have a meet, the spectral sequence
has infinite cycles at `y`. -/
theorem hasInfiniteCyclesAt_spectralSequence ⦃y z : κ⦄ (h : y + c = z) {S : Subobject (X.D z)}
    (hS : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) S) :
    X.spectralSequence.HasInfiniteCyclesAt y :=
  ⟨⟨_, X.isGLB_spectralSequence_cyclesSubobject h hS⟩⟩

/-- If the kernels of the composites `iⁿ` starting at `D (y - b)` have a join, the spectral
sequence has infinite boundaries at `y`. -/
theorem hasInfiniteBoundariesAt_spectralSequence ⦃x y : κ⦄ (h : x + b = y)
    {S : Subobject (X.D x)}
    (hS : IsLUB (Set.range fun n : ℕ ↦ kernelSubobject (X.iPow n (rfl : x + n • a = _))) S) :
    X.spectralSequence.HasInfiniteBoundariesAt y :=
  ⟨⟨_, X.isLUB_spectralSequence_boundariesSubobject h hS⟩⟩

/-- The spectral sequence of an exact couple has a limit page at `y` when the images of the
composites `iⁿ` ending at `D (y + c)` have a meet and the kernels of those starting at `D (y - b)`
have a join. -/
theorem hasLimitPageAt_spectralSequence ⦃x y z : κ⦄ (hz : y + c = z) (hx : x + b = y)
    {S : Subobject (X.D z)} {S' : Subobject (X.D x)}
    (hS : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) S)
    (hS' : IsLUB (Set.range fun n : ℕ ↦ kernelSubobject (X.iPow n (rfl : x + n • a = _))) S') :
    X.spectralSequence.HasLimitPageAt y where
  toHasInfiniteCyclesAt := X.hasInfiniteCyclesAt_spectralSequence hz hS
  toHasInfiniteBoundariesAt := X.hasInfiniteBoundariesAt_spectralSequence hx hS'

/-- The infinite cycles `Z_∞` at `y` are the preimage under `k : E y ⟶ D z` of the meet of the
images of the composites `iⁿ` ending at `D z`. -/
theorem spectralSequence_infiniteCycles ⦃y z : κ⦄ [X.spectralSequence.HasInfiniteCyclesAt y]
    (h : y + c = z) {S : Subobject (X.D z)}
    (hS : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) S) :
    X.spectralSequence.infiniteCycles y = (Subobject.pullback (X.k h)).obj S :=
  X.spectralSequence.infiniteCycles_eq_of_isGLB y (X.isGLB_spectralSequence_cyclesSubobject h hS)

/-- The infinite boundaries `B_∞` at `y` are the image under `j : D x ⟶ E y` of the join of the
kernels of the composites `iⁿ` starting at `D x`. -/
theorem spectralSequence_infiniteBoundaries ⦃x y : κ⦄
    [X.spectralSequence.HasInfiniteBoundariesAt y] (h : x + b = y) {S : Subobject (X.D x)}
    (hS : IsLUB (Set.range fun n : ℕ ↦ kernelSubobject (X.iPow n (rfl : x + n • a = _))) S) :
    X.spectralSequence.infiniteBoundaries y = (Subobject.exists (X.j h)).obj S :=
  X.spectralSequence.infiniteBoundaries_eq_of_isLUB y
    (X.isLUB_spectralSequence_boundariesSubobject h hS)

/-- If `k x = iⁿ u`, then `x` is a cycle on the page `n + 1`. -/
lemma factors_spectralSequence_cyclesSubobject ⦃r : ℤ⦄ ⦃n : ℕ⦄ (hn : n + 1 = r) ⦃w y z : κ⦄
    (h : y + c = z) (hw : w + n • a = z) {T : C} {x : T ⟶ X.E y} {u : T ⟶ X.D w}
    (hxu : x ≫ X.k h = u ≫ X.iPow n hw) :
    (X.spectralSequence.cyclesSubobject y r).Factors x := by
  have hx : ((Subobject.pullback (X.k h)).obj (imageSubobject (X.iPow n hw))).Factors x := by
    rw [pullback_factors_iff, hxu]
    exact imageSubobject_factors_comp_self _ _
  exact Subobject.factors_of_le _ (X.spectralSequence_cyclesSubobject hn h hw).ge hx

/-- The values of `j : D w ⟶ E y` are cycles on every page. -/
lemma factors_spectralSequence_cyclesSubobject_comp_j ⦃r : ℤ⦄ (hr : 1 ≤ r) ⦃w y : κ⦄
    (h : w + b = y) {T : C} (u : T ⟶ X.D w) :
    (X.spectralSequence.cyclesSubobject y r).Factors (u ≫ X.j h) :=
  X.factors_spectralSequence_cyclesSubobject (n := (r - 1).toNat) (by lia) rfl
    (sub_add_cancel _ _) (x := u ≫ X.j h) (u := 0) (by simp)

/-- **The differentials of an exact couple.** The differential of the page `r = n + 1` sends the
class of a cycle `x` with `k x = iⁿ u` to the class of `j u`. -/
theorem π_comp_spectralSequence_page_d ⦃r : ℤ⦄ ⦃n : ℕ⦄ (hn : n + 1 = r)
    ⦃w y y' z : κ⦄ (h : y + c = z) (hw : w + n • a = z) (hwy : w + b = y') {T : C}
    (x : T ⟶ (X.spectralSequence.pagePresentation y r).Z)
    (x' : T ⟶ (X.spectralSequence.pagePresentation y' r).Z) (u : T ⟶ X.D w)
    (hxu : x ≫ (X.spectralSequence.pagePresentation y r).Z.arrow ≫ X.k h = u ≫ X.iPow n hw)
    (hx' : x' ≫ (X.spectralSequence.pagePresentation y' r).Z.arrow = u ≫ X.j hwy) :
    x ≫ (X.spectralSequence.pagePresentation y r).π ≫ (X.spectralSequence.page r).d y y' =
      x' ≫ (X.spectralSequence.pagePresentation y' r).π := by
  obtain rfl : (r - 1).toNat = n := by lia
  have hd : y + c + (b - (r - 1).toNat • a) = y' := by rw [← hwy, h, ← hw]; abel
  have hd' : y + (c + b - (r - 1) • a) = y' := by
    rw [← hd, ← Int.toNat_of_nonneg (show 0 ≤ r - 1 by lia), natCast_zsmul, Int.toNat_natCast]
    abel
  rw [X.spectralSequence_page_d r (by lia) hd' hd]
  -- Replace the presentations of the pages by those of the derived couples, equal to them.
  have key : ∀ (P : SubquotientPresentation (X.E y) ((X.iterate (r - 1).toNat).E y))
      (P' : SubquotientPresentation (X.E y') ((X.iterate (r - 1).toNat).E y')),
      P = X.iteratePresentation y (r - 1).toNat → P' = X.iteratePresentation y' (r - 1).toNat →
      ∀ (x : T ⟶ P.Z) (x' : T ⟶ P'.Z), x ≫ P.Z.arrow ≫ X.k h = u ≫ X.iPow _ hw →
        x' ≫ P'.Z.arrow = u ≫ X.j hwy →
        x ≫ P.π ≫ (X.iterate (r - 1).toNat).d hd = x' ≫ P'.π := by
    rintro _ _ rfl rfl x x' hxu hx'
    exact X.iteratePresentation_π_comp_d _ h hw hwy hd x x' u hxu hx'
  exact key _ _ (X.spectralSequence_pagePresentation y r (by lia))
    (X.spectralSequence_pagePresentation y' r (by lia)) x x' hxu hx'

end Abelian

end ExactCouple

end TauCeti
