/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.PoleBound
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# Beilinson–Drinfeld Grassmannians with bounded poles

Let `f : X ⟶ B` be separated and smooth of relative dimension one. A `T`-point of the
Beilinson–Drinfeld Grassmannian of `GL_n` consists of legs `(x_i)_{i ∈ I}` and a chain of
modifications of vector bundles on `T ×_B X` with arbitrary poles along the graphs `Γ_{x_i}`. For
multiplicities `a, b : I → ℕ` this file defines the subfunctor of points at which the modifications
have poles bounded by the divisor `∑ a_i Γ_{x_i}` and their inverses have poles bounded by
`∑ b_i Γ_{x_i}`, the sums being over the legs of the respective block. For one block, if `E ⤳ 𝒪^n`
is the modification, this is the condition

`𝒪^n(-∑ b_i Γ_{x_i}) ⊆ E ⊆ 𝒪^n(∑ a_i Γ_{x_i})`.

These subfunctors grow with `a` and `b`, and the one for `a = b = 0` is the unit section. They
exhaust the Grassmannian on test schemes `T` for which `T ×_B X` is quasi-compact. When legs in a
common block collide, their multiplicities add up.

## Main declarations

* `TauCeti.AlgebraicGeometry.legsIdeal`: the ideal sheaf of the divisor `∑ a_i Γ_{x_i}` over the
  legs in a block;
* `TauCeti.AlgebraicGeometry.legsIdeal_eq_prod_of_mem_block`: merging blocks multiplies the ideals;
* `TauCeti.AlgebraicGeometry.eventually_hasPolesBoundedBy_legsIdeal`: if `T ×_B X` is
  quasi-compact, every morphism of vector bundles defined away from the legs has bounded poles at
  them;
* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded.baseChange_legsIdeal`,
  `TauCeti.AlgebraicGeometry.ModificationChain.eventually_isPoleBounded_legsIdeal`: base change of
  bounds at the legs, and their existence for every chain if `T ×_B X` is quasi-compact;
* `TauCeti.AlgebraicGeometry.BDGrassmannian.Point.IsPoleBounded`: points with bounded poles;
* `TauCeti.AlgebraicGeometry.bdGrassmannianBounded`: the subfunctor of points with bounded poles;
* `TauCeti.AlgebraicGeometry.bdGrassmannianBounded_zero`: the points without poles are the unit
  points;
* `TauCeti.AlgebraicGeometry.eventually_mem_bdGrassmannianBounded`,
  `TauCeti.AlgebraicGeometry.iSup_bdGrassmannianBounded_obj_eq_univ`: the bounded subfunctors
  exhaust the Grassmannian;
* `TauCeti.AlgebraicGeometry.bdGrassmannianBounded_preimage_bdGrassmannianReindex`: multiplicities
  add up along diagonals.

## References

* A. Beilinson, V. Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
  Section 5.3.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w w' u

noncomputable section

variable {B X : Scheme.{u}} {f : X ⟶ B} {I : Type w} [Fintype I] {J : Type w'} [Fintype J]
  {k : ℕ}

section LegsIdeal

variable {T T' : Over B}

open Classical in
/-- For `T`-points `(x_i)_{i ∈ I}` of `X` over `B`, a map `p : I → Fin k` and multiplicities
`a : I → ℕ`, the product of the `a i`-th powers of the kernel ideal sheaves of the graphs of the
`x_i` with `p i = j`. If `f` is separated and smooth of relative dimension one, it is the ideal
sheaf of the relative effective Cartier divisor `∑ a_i Γ_{x_i}` on `T ×_B X`, the sum being over the
`i` with `p i = j`. -/
def legsIdeal (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (a : I → ℕ) (j : Fin k) :
    (pullback T.hom f).IdealSheafData :=
  ∏ i with p i = j, (graphSection (x i)).ker ^ a i

open Classical in
/-- The ideal sheaf `legsIdeal p x a j` is the product of the `a i`-th powers of the kernel ideal
sheaves of the graphs of the `x_i` with `p i = j`. -/
lemma legsIdeal_def (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (a : I → ℕ) (j : Fin k) :
    legsIdeal p x a j = ∏ i with p i = j, (graphSection (x i)).ker ^ a i := (rfl)

/-- With all multiplicities zero the ideal of the legs is the unit ideal. -/
@[simp]
lemma legsIdeal_zero (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) : legsIdeal p x 0 = ⊤ := by
  ext1 j
  simp [legsIdeal_def, ← Scheme.IdealSheafData.one_eq_top]

/-- Adding multiplicities multiplies the ideals of the legs. -/
lemma legsIdeal_add (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (a b : I → ℕ) (j : Fin k) :
    legsIdeal p x (a + b) j = legsIdeal p x a j * legsIdeal p x b j := by
  simp [legsIdeal_def, pow_add, Finset.prod_mul_distrib]

/-- Scaling the multiplicities by `m` raises the ideals of the legs to the `m`-th power. -/
lemma legsIdeal_nsmul (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (m : ℕ) (a : I → ℕ) (j : Fin k) :
    legsIdeal p x (m • a) j = legsIdeal p x a j ^ m := by
  simp [legsIdeal_def, mul_comm m, pow_mul, Finset.prod_pow]

/-- The ideals of the legs decrease in the multiplicities. -/
lemma legsIdeal_antitone (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) : Antitone (legsIdeal p x) := by
  intro a b h j
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [legsIdeal_add]
  exact mul_le_of_le_one_right bot_le (le_top.trans_eq Scheme.IdealSheafData.one_eq_top.symm)

/-- The open `legsCompl p x j` is the complement of the zero locus of the ideal of the legs with all
multiplicities one. -/
lemma compl_support_legsIdeal_one (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (j : Fin k) :
    (legsIdeal p x 1 j).support.compl = legsCompl p x j := by
  simp [legsIdeal_def, legsCompl_def]

/-- If `f` is separated, the ideals of the legs commute with base change in `T`. -/
lemma legsIdeal_comp [IsSeparated f] (p : I → Fin k) (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f))
    (a : I → ℕ) (j : Fin k) :
    legsIdeal p (fun i ↦ φ ≫ x i) a j = (legsIdeal p x a j).comap (baseChangeMap f φ) := by
  simp only [legsIdeal_def, ker_graphSection_comp, ← Scheme.IdealSheafData.comap_pow,
    ← Scheme.IdealSheafData.comap_prod]

/-- **Colliding legs add their multiplicities.** If the legs `y` are repeated along `ζ : I → J`, the
ideal of the repeated legs is the ideal of the legs `y` in which the multiplicity of `y_l` is the
sum of the multiplicities of the `i` with `ζ i = l`. -/
lemma legsIdeal_comp_index [DecidableEq J] (ζ : I → J) (q : J → Fin k) (y : J → (T ⟶ Over.mk f))
    (a : I → ℕ) (j : Fin k) :
    legsIdeal (q ∘ ζ) (y ∘ ζ) a j = legsIdeal q y (fun l ↦ ∑ i with ζ i = l, a i) j := by
  classical
  simp only [legsIdeal_def, Function.comp_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_fiberwise_of_maps_to (g := ζ) (t := {l | q l = j}) (by simp)]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  refine Finset.prod_congr ?_ fun i hi ↦ by simp_all
  ext i
  simp_all

/-- If block `j` consists of the single leg `x_i`, the ideal of the legs in this block is the
`a i`-th power of the ideal of the graph of `x_i`. -/
lemma legsIdeal_eq_pow {p : I → Fin k} (x : I → (T ⟶ Over.mk f)) (a : I → ℕ) {i : I} {j : Fin k}
    (hj : ∀ i', p i' = j ↔ i' = i) : legsIdeal p x a j = (graphSection (x i)).ker ^ a i := by
  classical
  simp only [legsIdeal_def, hj, Finset.prod_filter, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- **Merging blocks multiplies the ideals of the legs.** If the blocks `l` of `c` with
`s j ≤ l < s (j + 1)` are merged into the block `j` of `d`, the ideal of the legs in the block `j`
of `d` is the product of the ideals of the legs in these blocks of `c`. -/
lemma legsIdeal_eq_prod_of_mem_block {m : ℕ} {c : I → Fin k} {d : I → Fin m}
    (x : I → (T ⟶ Over.mk f)) (a : I → ℕ) (s : Fin (m + 1) →o Fin (k + 1))
    (hcd : ∀ i, s (d i).castSucc ≤ (c i).castSucc ∧ (c i).castSucc < s (d i).succ) (j : Fin m) :
    legsIdeal d x a j =
      ∏ l with s j.castSucc ≤ l.castSucc ∧ l.castSucc < s j.succ, legsIdeal c x a l := by
  classical
  simp only [legsIdeal_def]
  rw [← Finset.prod_fiberwise_of_maps_to (g := c)
    (t := {l | s j.castSucc ≤ l.castSucc ∧ l.castSucc < s j.succ})
    fun i hi ↦ by simpa [← (Finset.mem_filter.mp hi).2] using hcd i]
  refine Finset.prod_congr rfl fun l hl ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  -- The intervals `[s j, s (j + 1))` for distinct `j` are disjoint.
  exact s.monotone.eq_of_castSucc_le_and_lt_succ (hcd i) (Finset.mem_filter.mp hl).2

/-- If `f` is separated and smooth of relative dimension one, the ideal of the legs is the ideal
sheaf of a relative effective Cartier divisor. -/
lemma isRelativeEffectiveCartier_legsIdeal [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (a : I → ℕ) (j : Fin k) :
    (legsIdeal p x a j).IsRelativeEffectiveCartier (pullback.fst T.hom f) :=
  isRelativeEffectiveCartier_prod fun i _ ↦ isRelativeEffectiveCartier_pow
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
      (graphSection_fst (x i))) _

/-- The ideal of the legs commutes with base change along `φ : T' ⟶ T` also as a line bundle: the
canonical morphism from the pullback of the ideal sheaf to the ideal sheaf of the inverse image is
an isomorphism. -/
theorem isIso_pullbackSheafHom_legsIdeal [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (p : I → Fin k) (φ : T' ⟶ T) (x : I → (T ⟶ Over.mk f)) (a : I → ℕ) (j : Fin k) :
    IsIso ((legsIdeal p x a j).pullbackSheafHom (baseChangeMap f φ)) :=
  Scheme.IdealSheafData.isIso_pullbackSheafHom _ _
    (isRelativeEffectiveCartier_legsIdeal p x a j).isEffectiveCartier
    (legsIdeal_comp p φ x a j ▸ (isRelativeEffectiveCartier_legsIdeal p _ a j).isEffectiveCartier)

/-- If `f` is separated and locally of finite type, the divisor `∑ a_i Γ_{x_i}` of the legs in a
block, which is the closed subscheme cut out by their ideal, is finite over `T`. -/
instance isFinite_legsIdeal_subschemeι_comp [IsSeparated f] [LocallyOfFiniteType f]
    (p : I → Fin k) (x : I → (T ⟶ Over.mk f)) (a : I → ℕ) (j : Fin k) :
    IsFinite ((legsIdeal p x a j).subschemeι ≫ pullback.fst T.hom f) := by
  classical
  -- The ideal is a product of kernels of graphs, the one of `x_i` occurring `a i` times.
  have h : legsIdeal p x a j = ∏ y ∈ ({i | p i = j} : Finset I).sigma fun i ↦ Finset.range (a i),
      (graphSection (x y.fst)).ker := by
    simp [legsIdeal_def, Finset.prod_sigma]
  rw [h]
  exact isFinite_prod_ker_finset fun y _ ↦ graphSection_fst (x y.fst)

end LegsIdeal

section Chain

variable {p : I → Fin k} {n : ℕ} {T T' : Over B} {x : I → (T ⟶ Over.mk f)} {a b : I → ℕ}
  {C : ModificationChain n (legsCompl p x)} [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- **Base change of bounds at the legs.** If the poles of a chain of modifications on `T ×_B X` are
bounded by multiplicities at the legs `x_i`, then those of its pullback along `φ × id_X`, for
`φ : T' ⟶ T`, are bounded by the same multiplicities at the legs `φ ≫ x_i`. -/
theorem ModificationChain.isPoleBounded.baseChange_legsIdeal
    (hC : isPoleBounded (legsIdeal p x a) (legsIdeal p x b) C) (φ : T' ⟶ T)
    {W : Fin k → (Limits.pullback T'.hom f).Opens}
    (hW : ∀ j, W j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl p x j) :
    isPoleBounded (legsIdeal p (fun i ↦ φ ≫ x i) a) (legsIdeal p (fun i ↦ φ ≫ x i) b)
      ((ModificationChain.pullback (baseChangeMap f φ) hW).obj C) := by
  have := isIso_pullbackSheafHom_legsIdeal p φ x a
  have := isIso_pullbackSheafHom_legsIdeal p φ x b
  rw [funext (legsIdeal_comp p φ x a), funext (legsIdeal_comp p φ x b)]
  exact hC.pullback (baseChangeMap f φ) hW

/-- **Poles at the legs are bounded** if `T ×_B X` is quasi-compact: those of a morphism of vector
bundles defined away from the graphs of the legs in a block are bounded by `m ∑ Γ_{x_i}` for all
sufficiently large `m`. -/
theorem eventually_hasPolesBoundedBy_legsIdeal [CompactSpace ↥(Limits.pullback T.hom f)]
    {j : Fin k} {E F : FiniteLocallyFreeSheaf (Limits.pullback T.hom f)}
    (φ : (FiniteLocallyFreeSheaf.pullback (legsCompl p x j).ι).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (legsCompl p x j).ι).obj F) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (FiniteLocallyFreeSheaf.toModuleHom φ).HasPolesBoundedBy (legsIdeal p x (fun _ ↦ m) j) := by
  have h := FiniteLocallyFreeSheaf.eventually_hasPolesBoundedBy_pow
    (isRelativeEffectiveCartier_legsIdeal p x 1 j).isEffectiveCartier.fg_ideal
    (compl_support_legsIdeal_one p x j).le φ
  refine h.mono fun m hm ↦ ?_
  have hm' : (fun _ ↦ m) = m • (1 : I → ℕ) := by ext; simp
  rwa [hm', legsIdeal_nsmul p x m 1]

variable (C) in
/-- **The poles at the legs are bounded** if `T ×_B X` is quasi-compact: those of a chain of
modifications and of the inverse modifications are bounded by `m ∑ Γ_{x_i}` for all sufficiently
large `m`. -/
theorem ModificationChain.eventually_isPoleBounded_legsIdeal
    [CompactSpace ↥(Limits.pullback T.hom f)] :
    ∀ᶠ m : ℕ in Filter.atTop,
      isPoleBounded (legsIdeal p x fun _ ↦ m) (legsIdeal p x fun _ ↦ m) C :=
  (Filter.eventually_all.mpr fun j ↦
    (eventually_hasPolesBoundedBy_legsIdeal (C.modification j).hom).and
      (eventually_hasPolesBoundedBy_legsIdeal (C.modification j).inv)).mono
        fun _ ↦ isPoleBounded_iff.mpr

end Chain

namespace BDGrassmannian

variable {p : I → Fin k} {n : ℕ} {T T' : Over B} {a a' b b' : I → ℕ}

/-- A point of the Beilinson–Drinfeld Grassmannian with legs `(x_i)` **has poles bounded by the
multiplicities `a` and `b`** if the poles of its `j`-th modification are bounded by the ideal of
`∑ a_i Γ_{x_i}` and those of the inverse of this modification by the ideal of `∑ b_i Γ_{x_i}`, both
sums being over the `i` with `p i = j`. -/
def Point.IsPoleBounded (a b : I → ℕ) (c : Point f p n T) : Prop :=
  c.lift (fun x C ↦ ModificationChain.isPoleBounded (legsIdeal p x a) (legsIdeal p x b)
    C.toModificationChain) fun _ _ _ ⟨e⟩ ↦ propext <|
      (ModificationChain.isPoleBounded _ _).prop_iff_of_iso
        ((FramedModificationChain.forget n _).mapIso e)

/-- The point given by legs `x` and a framed chain has poles bounded by `a` and `b` if and only if
the chain has poles bounded by the corresponding ideals of the legs. -/
@[simp]
lemma Point.isPoleBounded_mk {x : I → (T ⟶ Over.mk f)}
    {C : FramedModificationChain n (legsCompl p x)} : (Point.mk x C).IsPoleBounded a b ↔
      ModificationChain.isPoleBounded (legsIdeal p x a) (legsIdeal p x b) C.toModificationChain :=
  Iff.of_eq (lift_mk _ _ x C)

/-- Bounds on the poles are weaker for larger multiplicities. -/
theorem Point.IsPoleBounded.mono {c : Point f p n T} (hc : c.IsPoleBounded a b) (ha : a ≤ a')
    (hb : b ≤ b') : c.IsPoleBounded a' b' := by
  obtain ⟨x, C, rfl⟩ := c.exists_mk_eq
  exact isPoleBounded_mk.mpr <| ModificationChain.isPoleBounded_anti (legsIdeal_antitone p x ha)
    (legsIdeal_antitone p x hb) _ (isPoleBounded_mk.mp hc)

/-- The unit points satisfy all bounds on the poles. -/
@[simp]
theorem Point.isPoleBounded_unit (a b : I → ℕ) (x : I → (T ⟶ Over.mk f)) :
    (Point.unit p n x).IsPoleBounded a b := by
  rw [unit_eq_mk, isPoleBounded_mk]
  exact ModificationChain.isPoleBounded_trivial _ _

/-- **Bounds on poles along diagonals.** The point obtained by repeating legs along `ζ : I → J` has
poles bounded by multiplicities `a` and `b` if and only if the original point has poles bounded by
the sums of `a` and `b` over the fibres of `ζ`. -/
@[simp]
theorem Point.isPoleBounded_reindex_iff [DecidableEq J] {ζ : I → J} (hζ : ζ.Surjective)
    {q : J → Fin k} (c : Point f q n T) : (c.reindex hζ).IsPoleBounded a b ↔
      c.IsPoleBounded (fun l ↦ ∑ i with ζ i = l, a i) (fun l ↦ ∑ i with ζ i = l, b i) := by
  obtain ⟨y, C, rfl⟩ := c.exists_mk_eq
  rw [reindex_mk, isPoleBounded_mk, isPoleBounded_mk, funext (legsIdeal_comp_index ζ q y a),
    funext (legsIdeal_comp_index ζ q y b)]
  exact ModificationChain.isPoleBounded_restrict_iff_of_eq (legsCompl_comp_of_surjective hζ q y)

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- Bounds on the poles are preserved by pullback of points along `φ : T' ⟶ T`. -/
theorem Point.IsPoleBounded.map {c : Point f p n T} (hc : c.IsPoleBounded a b) (φ : T' ⟶ T) :
    (c.map φ).IsPoleBounded a b := by
  obtain ⟨x, C, rfl⟩ := c.exists_mk_eq
  rw [map_mk, isPoleBounded_mk, baseChange_def]
  exact (isPoleBounded_mk.mp hc).baseChange_legsIdeal φ _

end BDGrassmannian

section Functor

open BDGrassmannian

variable (f) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (p : I → Fin k) (n : ℕ)

/-- The **Beilinson–Drinfeld Grassmannian with bounded poles**: the subfunctor of the
Beilinson–Drinfeld Grassmannian of `GL_n` of points with legs `(x_i)` at which the poles of the
modifications are bounded by `∑ a_i Γ_{x_i}` and those of their inverses by `∑ b_i Γ_{x_i}`, the
sums being over the legs in the block of the modification. -/
def bdGrassmannianBounded (a b : I → ℕ) : Subfunctor (bdGrassmannian f p n) where
  obj _ := {c | c.IsPoleBounded a b}
  map φ _ hc := Point.IsPoleBounded.map hc φ.unop

variable {a a' b b' : I → ℕ}

variable {f p n} in
/-- A point lies in the subfunctor with bounded poles if and only if it has bounded poles. -/
@[simp]
lemma mem_bdGrassmannianBounded_obj_iff {T : (Over B)ᵒᵖ} {c : (bdGrassmannian f p n).obj T} :
    c ∈ (bdGrassmannianBounded f p n a b).obj T ↔ Point.IsPoleBounded a b c := (Iff.rfl)

/-- The subfunctors with bounded poles grow with the multiplicities. -/
@[gcongr]
theorem bdGrassmannianBounded_mono (ha : a ≤ a') (hb : b ≤ b') :
    bdGrassmannianBounded f p n a b ≤ bdGrassmannianBounded f p n a' b' :=
  fun _ _ hc ↦ mem_bdGrassmannianBounded_obj_iff.mpr <|
    (mem_bdGrassmannianBounded_obj_iff.mp hc).mono ha hb

/-- **Points without poles are unit points**: the subfunctor with all multiplicities zero is the
unit section. -/
theorem bdGrassmannianBounded_zero :
    bdGrassmannianBounded f p n 0 0 = Subfunctor.range (bdGrassmannianUnit f p n) := by
  ext T c
  obtain ⟨x, C, rfl⟩ := Point.exists_mk_eq c
  refine (mem_bdGrassmannianBounded_obj_iff.trans Point.isPoleBounded_mk).trans ?_
  rw [legsIdeal_zero,
    FramedModificationChain.isPoleBounded_top_iff_nonempty_iso_trivial fun _ ↦ inferInstance]
  constructor
  · intro h
    exact ⟨ULift.up x, (Point.unit_eq_mk x).trans (Point.mk_eq_mk_iff_nonempty_iso.mpr h)⟩
  · rintro ⟨⟨(y : I → (T.unop ⟶ Over.mk f))⟩, h⟩
    -- The unit section sends legs to the unit point with these legs, by definition.
    have h' : Point.unit p n y = Point.mk x C := h
    obtain rfl : y = x := by simpa using congrArg Point.legs h'
    rwa [Point.unit_eq_mk, Point.mk_eq_mk_iff_nonempty_iso] at h'

/-- The unit section lies in every subfunctor with bounded poles. -/
theorem range_bdGrassmannianUnit_le_bdGrassmannianBounded (a b : I → ℕ) :
    Subfunctor.range (bdGrassmannianUnit f p n) ≤ bdGrassmannianBounded f p n a b :=
  (bdGrassmannianBounded_zero f p n).symm.trans_le
    (bdGrassmannianBounded_mono f p n zero_le zero_le)

variable {f p n} in
/-- **Every point has bounded poles** if `T ×_B X` is quasi-compact, for instance if `T` and `f` are
quasi-compact: the poles of the modifications and of their inverses are bounded by `m ∑ Γ_{x_i}` for
all sufficiently large `m`. -/
theorem eventually_mem_bdGrassmannianBounded {T : (Over B)ᵒᵖ}
    [CompactSpace ↥(pullback T.unop.hom f)] (c : (bdGrassmannian f p n).obj T) :
    ∀ᶠ m : ℕ in Filter.atTop, c ∈ (bdGrassmannianBounded f p n (fun _ ↦ m) fun _ ↦ m).obj T := by
  obtain ⟨x, C, rfl⟩ := Point.exists_mk_eq c
  exact C.toModificationChain.eventually_isPoleBounded_legsIdeal.mono fun m hm ↦
    mem_bdGrassmannianBounded_obj_iff.mpr (Point.isPoleBounded_mk.mpr hm)

/-- **The subfunctors with bounded poles exhaust the Beilinson–Drinfeld Grassmannian** on test
schemes `T` for which `T ×_B X` is quasi-compact. -/
theorem iSup_bdGrassmannianBounded_obj_eq_univ (T : (Over B)ᵒᵖ)
    [CompactSpace ↥(pullback T.unop.hom f)] :
    (⨆ m : ℕ, bdGrassmannianBounded f p n (fun _ ↦ m) fun _ ↦ m).obj T = Set.univ := by
  rw [Subfunctor.iSup_obj, Set.eq_univ_iff_forall]
  exact fun c ↦ Set.mem_iUnion.mpr (eventually_mem_bdGrassmannianBounded c).exists

end Functor

section Reindex

variable {I J : Type w} [Fintype I] [Fintype J] [DecidableEq J] (f) [IsSeparated f]
  [SmoothOfRelativeDimension 1 f] {ζ : I → J} (q : J → Fin k) (n : ℕ)

/-- **Multiplicities add up along diagonals.** Under the morphism of Beilinson–Drinfeld
Grassmannians which repeats legs along a surjection `ζ : I → J`, the preimage of the subfunctor with
poles bounded by `a` and `b` is the one with poles bounded by the sums of `a` and `b` over the
fibres of `ζ`. For instance, when two legs collide, the bounds `1` and `1` become the bound `2`. -/
theorem bdGrassmannianBounded_preimage_bdGrassmannianReindex (hζ : ζ.Surjective) (a b : I → ℕ) :
    (bdGrassmannianBounded f (q ∘ ζ) n a b).preimage (bdGrassmannianReindex f q n hζ) =
      bdGrassmannianBounded f q n (fun l ↦ ∑ i with ζ i = l, a i)
        fun l ↦ ∑ i with ζ i = l, b i := by
  ext T c
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_bdGrassmannianBounded_obj_iff,
    mem_bdGrassmannianBounded_obj_iff]
  -- The morphism sends `c` to `c.reindex hζ`, by definition.
  exact BDGrassmannian.Point.isPoleBounded_reindex_iff hζ c

end Reindex

end
end TauCeti.AlgebraicGeometry
