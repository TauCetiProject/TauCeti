/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.Limits.FiberPower
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Distinct fibre powers of separated morphisms

For a separated morphism of schemes `f : Y ⟶ X` and a natural number `m`, the *ordered distinct
`m`-th fibre power* `TauCeti.AlgebraicGeometry.distinctFiberPower f m` is the open subscheme of
the `m`-fold fibre power `(tensorPow (Over.mk f) m).left` obtained by removing the ranges of all
partial diagonals `Δ_{i,j}` for `i ≠ j`. For `m = 0` it is `X`, and for `m = 1` it is `Y`.
A multiplicative morphism property stable under base change passes to projections onto pairs
of distinct coordinates (`fiberPowerPairProj_of_hom`).

When `f` is also locally of finite type and formally unramified, its diagonal is both an open
immersion and a closed immersion, so each partial diagonal is clopen and `distinctFiberPower.ι f m`
is a clopen immersion. When `f` is finite and unramified, `distinctFiberPower.toBase f m` and every
coordinate-selection map `distinctFiberPower.mapEmb f a` (for `a : Fin k ↪ Fin m`) are finite and
unramified.

The symmetric group `Equiv.Perm (Fin m)` acts freely on `distinctFiberPower f m` over `X` by
permuting the factors (`distinctFiberPower.permAction`), and formation of `distinctFiberPower f m`
commutes with arbitrary base change `g : X' ⟶ X` (`distinctFiberPower.baseChangeIso`).

## Main definitions

* `TauCeti.AlgebraicGeometry.fiberPowerPairProj`: projection onto a pair of factors `(i, j)`.
* `TauCeti.AlgebraicGeometry.distinctFiberPowerOpens`: open complement of all partial diagonals.
* `TauCeti.AlgebraicGeometry.distinctFiberPower`: the scheme of ordered distinct `m`-tuples over
  `X`, with `ι`, `toBase`, `proj`, `lift`, `zeroIso`, and `oneIso`.
* `TauCeti.AlgebraicGeometry.distinctFiberPower.mapEmb`, `forgetLast`, `forgetAt`, and
  `permAction`: contravariant functoriality along injections, forgetful maps, and the free
  `Equiv.Perm (Fin m)` action.
* `TauCeti.AlgebraicGeometry.distinctFiberPower.baseChangeIso`: arbitrary base change.
* `TauCeti.AlgebraicGeometry.distinctFiberPower.congrIso`: transport along an isomorphism
  of the source over the base.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits MonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

variable {Y X : Scheme.{u}} (f : Y ⟶ X)

/-- Projection of the `m`-fold fibre power of `f : Y ⟶ X` onto its `(i, j)` pair of factors. -/
noncomputable def fiberPowerPairProj (m : ℕ) (i j : Fin m) :
    (tensorPow (Over.mk f) m).left ⟶ pullback f f :=
  pullback.lift (tensorPow.π (Over.mk f) m i).left (tensorPow.π (Over.mk f) m j).left
    ((Over.w (tensorPow.π (Over.mk f) m i)).trans (Over.w (tensorPow.π (Over.mk f) m j)).symm)

/-- The first component of `fiberPowerPairProj` is the `i`-th coordinate projection. -/
@[reassoc (attr := simp)] theorem fiberPowerPairProj_fst (m : ℕ) (i j : Fin m) :
    fiberPowerPairProj f m i j ≫ pullback.fst f f = (tensorPow.π (Over.mk f) m i).left :=
  pullback.lift_fst _ _ _

/-- The second component of `fiberPowerPairProj` is the `j`-th coordinate projection. -/
@[reassoc (attr := simp)] theorem fiberPowerPairProj_snd (m : ℕ) (i j : Fin m) :
    fiberPowerPairProj f m i j ≫ pullback.snd f f = (tensorPow.π (Over.mk f) m j).left :=
  pullback.lift_snd _ _ _

/-- Swapping the two selected coordinates composes the pair projection with pullback symmetry. -/
theorem fiberPowerPairProj_swap (n : ℕ) (i j : Fin n) :
    fiberPowerPairProj f n j i = fiberPowerPairProj f n i j ≫ (pullbackSymmetry f f).hom := by
  apply pullback.hom_ext <;> simp

open CartesianMonoidalCategory in
/-- A multiplicative morphism property stable under base change passes to the projection
onto two distinct coordinates of a fibre power. -/
theorem fiberPowerPairProj_of_hom {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] (hf : P f) (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    P (fiberPowerPairProj f n i j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have h0 (j : Fin n) : P (fiberPowerPairProj f (n + 1) 0 j.succ) := by
      let p := tensorPow.π (Over.mk f) n j
      have hp : P p.left := tensorPow_π_left_of_hom (P := P) (X := Over.mk f) hf n j
      have heq : fiberPowerPairProj f (n + 1) 0 j.succ = (Over.mk f ◁ p).left := by
        apply pullback.hom_ext
        · rw [fiberPowerPairProj_fst, tensorPow.π_zero, Over.fst_left]
          exact (Over.whiskerLeft_left_fst p (R := Over.mk f)).symm
        · rw [fiberPowerPairProj_snd, tensorPow.π_succ, Over.comp_left, Over.snd_left]
          exact (Over.whiskerLeft_left_snd p (R := Over.mk f)).symm
      rw [heq]
      exact P.of_isPullback (Over.isPullback_whiskerLeft (Over.mk f) p) hp
    revert hij
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact Fin.cases (fun h ↦ (h rfl).elim) (fun j _ ↦ h0 j) j
    · refine Fin.cases (fun _ ↦ ?_) (fun j h ↦ ?_) j
      · rw [fiberPowerPairProj_swap f (n + 1) 0 i.succ]
        exact P.comp_mem _ _ (h0 i) (P.of_isIso _)
      · have heq : fiberPowerPairProj f (n + 1) i.succ j.succ =
            (snd (Over.mk f) (tensorPow (Over.mk f) n)).left ≫ fiberPowerPairProj f n i j := by
          apply pullback.hom_ext <;>
            simp only [fiberPowerPairProj_fst, fiberPowerPairProj_snd, tensorPow.π_succ,
              Over.comp_left, Category.assoc]
        rw [heq, Over.snd_left]
        exact P.comp_mem _ _ (P.pullback_snd _ _ hf)
          (ih i j (fun e ↦ h (congrArg Fin.succ e)))

section DistinctOpens

variable [IsSeparated f]

/-- Open subscheme of the `m`-fold fibre power of `f` obtained by removing all partial diagonals
`Δ_{i,j}` for `i ≠ j`. -/
noncomputable def distinctFiberPowerOpens (m : ℕ) : (tensorPow (Over.mk f) m).left.Opens :=
  ⟨⋂ (i : Fin m) (j : Fin m) (_ : i ≠ j),
      (fiberPowerPairProj f m i j ⁻¹' Set.range (pullback.diagonal f))ᶜ,
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦
        ((pullback.diagonal f).isClosedEmbedding.isClosed_range.preimage
          (fiberPowerPairProj f m i j).continuous).isOpen_compl⟩

/-- Underlying set of `distinctFiberPowerOpens f m`: the complement of all partial diagonals. -/
@[simp] theorem coe_distinctFiberPowerOpens (m : ℕ) :
    (distinctFiberPowerOpens f m : Set (tensorPow (Over.mk f) m).left) =
      ⋂ (i : Fin m) (j : Fin m) (_ : i ≠ j),
        (fiberPowerPairProj f m i j ⁻¹' Set.range (pullback.diagonal f))ᶜ := (rfl)

/-- A point lies in `distinctFiberPowerOpens f m` iff no distinct pair maps to the diagonal. -/
@[simp] theorem mem_distinctFiberPowerOpens_iff (m : ℕ) (x : (tensorPow (Over.mk f) m).left) :
    x ∈ distinctFiberPowerOpens f m ↔
      ∀ i j : Fin m, i ≠ j → fiberPowerPairProj f m i j x ∉ Set.range (pullback.diagonal f) := by
  rw [← SetLike.mem_coe, coe_distinctFiberPowerOpens]
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage]

/-- In degree `0` there are no partial diagonals, so the distinct locus is the whole scheme. -/
@[simp] theorem distinctFiberPowerOpens_zero : distinctFiberPowerOpens f 0 = ⊤ :=
  SetLike.ext fun x ↦ (mem_distinctFiberPowerOpens_iff f 0 x).trans
    ⟨fun _ ↦ trivial, fun _ i ↦ Fin.elim0 i⟩

/-- In degree `1` there are no distinct index pairs, so the distinct locus is the whole scheme. -/
@[simp] theorem distinctFiberPowerOpens_one : distinctFiberPowerOpens f 1 = ⊤ :=
  SetLike.ext fun x ↦ (mem_distinctFiberPowerOpens_iff f 1 x).trans
    ⟨fun _ ↦ trivial, fun _ i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- For a separated unramified morphism, the distinct locus in every fibre power is closed. -/
theorem isClosed_distinctFiberPowerOpens [FormallyUnramified f] [LocallyOfFiniteType f] (m : ℕ) :
    IsClosed (distinctFiberPowerOpens f m : Set (tensorPow (Over.mk f) m).left) := by
  rw [coe_distinctFiberPowerOpens]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_compl_iff.mpr ((pullback.diagonal f).isOpenEmbedding.isOpen_range.preimage
      (fiberPowerPairProj f m i j).continuous)

/-- For a separated unramified morphism, the distinct locus in every fibre power is clopen. -/
theorem isClopen_distinctFiberPowerOpens [FormallyUnramified f] [LocallyOfFiniteType f] (m : ℕ) :
    IsClopen (distinctFiberPowerOpens f m : Set (tensorPow (Over.mk f) m).left) :=
  ⟨isClosed_distinctFiberPowerOpens f m, (distinctFiberPowerOpens f m).isOpen⟩

end DistinctOpens

/-- The scheme of ordered distinct `m`-tuples of `f : Y ⟶ X`: the open complement of all partial
diagonals in the `m`-fold fibre power of `f`. -/
noncomputable def distinctFiberPower [IsSeparated f] (m : ℕ) : Scheme.{u} :=
  (distinctFiberPowerOpens f m).toScheme

namespace distinctFiberPower

variable [IsSeparated f]

/-- The open immersion of `distinctFiberPower f m` into the `m`-fold fibre power of `f`. -/
noncomputable def ι (m : ℕ) : distinctFiberPower f m ⟶ (tensorPow (Over.mk f) m).left :=
  (distinctFiberPowerOpens f m).ι

instance isOpenImmersion_ι (m : ℕ) : IsOpenImmersion (ι f m) :=
  inferInstanceAs (IsOpenImmersion (distinctFiberPowerOpens f m).ι)

/-- The canonical morphism from `distinctFiberPower f m` to the base `X`. -/
noncomputable def toBase (m : ℕ) : distinctFiberPower f m ⟶ X :=
  ι f m ≫ (tensorPow (Over.mk f) m).hom

/-- Unfolding lemma for `distinctFiberPower.toBase`. -/
lemma toBase_def (m : ℕ) : toBase f m = ι f m ≫ (tensorPow (Over.mk f) m).hom := (rfl)

/-- The `i`-th coordinate projection from `distinctFiberPower f m` to `Y`. -/
noncomputable def proj (m : ℕ) (i : Fin m) : distinctFiberPower f m ⟶ Y :=
  ι f m ≫ (tensorPow.π (Over.mk f) m i).left

/-- Unfolding lemma for `distinctFiberPower.proj`. -/
lemma proj_def (m : ℕ) (i : Fin m) : proj f m i = ι f m ≫ (tensorPow.π (Over.mk f) m i).left :=
  (rfl)

/-- Each coordinate projection lies over `toBase`. -/
@[reassoc (attr := simp)]
theorem proj_comp (m : ℕ) (i : Fin m) : proj f m i ≫ f = toBase f m := by
  simp only [proj, toBase, Category.assoc]; congr 1; exact Over.w (tensorPow.π (Over.mk f) m i)

/-- The image of `ι f m` is the open complement of all partial diagonals. -/
theorem range_ι (m : ℕ) :
    Set.range (ι f m) = (distinctFiberPowerOpens f m : Set (tensorPow (Over.mk f) m).left) :=
  (distinctFiberPowerOpens f m).range_ι

instance isClosedImmersion_ι [FormallyUnramified f] [LocallyOfFiniteType f] (m : ℕ) :
    IsClosedImmersion (ι f m) :=
  .of_isPreimmersion _ (by rw [range_ι]; exact isClosed_distinctFiberPowerOpens f m)

@[simp↓] lemma ι_mem_distinctFiberPowerOpens (m : ℕ) (x : distinctFiberPower f m) :
    ι f m x ∈ distinctFiberPowerOpens f m := x.property

/-- No point of `distinctFiberPower f m` maps to the diagonal under distinct projections. -/
theorem fiberPowerPairProj_notMem_range_diagonal (m : ℕ) (x : distinctFiberPower f m) {i j : Fin m}
    (hij : i ≠ j) :
    fiberPowerPairProj f m i j (ι f m x) ∉ Set.range (pullback.diagonal f) :=
  (mem_distinctFiberPowerOpens_iff f m (ι f m x)).mp
    (ι_mem_distinctFiberPowerOpens f m x) i j hij

/-- Pairing the coordinate projections gives the ambient pair map after inclusion. -/
@[reassoc] lemma lift_proj_pair_eq (m : ℕ) (i j : Fin m) :
    pullback.lift (proj f m i) (proj f m j) (by rw [proj_comp, proj_comp]) =
      ι f m ≫ fiberPowerPairProj f m i j := by apply pullback.hom_ext <;> simp [proj]

/-- Morphisms into `distinctFiberPower f m` are determined by their base and projections. -/
theorem hom_ext {T : Scheme.{u}} (m : ℕ) {a b : T ⟶ distinctFiberPower f m}
    (hbase : a ≫ toBase f m = b ≫ toBase f m)
    (hproj : ∀ i : Fin m, a ≫ proj f m i = b ≫ proj f m i) : a = b := by
  rw [← cancel_mono (ι f m)]
  apply tensorPow.left_hom_ext
  · simpa only [Category.assoc, ← toBase_def] using hbase
  · intro i
    simpa only [Category.assoc, ← proj_def] using hproj i

/-- For `m ≥ 1`, morphisms into `distinctFiberPower f m` are determined by their projections. -/
theorem hom_ext_of_neZero {T : Scheme.{u}} (m : ℕ) [NeZero m] {a b : T ⟶ distinctFiberPower f m}
    (hproj : ∀ i : Fin m, a ≫ proj f m i = b ≫ proj f m i) : a = b :=
  hom_ext f m (by rw [← proj_comp f m 0, ← Category.assoc, hproj 0, Category.assoc]) hproj

/-- Universal property of `distinctFiberPower f m`: lift a tuple over `g₀ : T ⟶ X` whose pairwise
projections avoid the diagonal of `f`. -/
noncomputable def lift {T : Scheme.{u}} (m : ℕ) (g₀ : T ⟶ X) (g : Fin m → (T ⟶ Y))
    (hg : ∀ i, g i ≫ f = g₀)
    (hdisj : ∀ (t : T) (i j : Fin m), i ≠ j →
      pullback.lift (g i) (g j) (by rw [hg i, hg j]) t ∉ Set.range (pullback.diagonal f)) :
    T ⟶ distinctFiberPower f m :=
  let g' : Fin m → (Over.mk g₀ ⟶ Over.mk f) := fun i ↦ Over.homMk (g i) (hg i)
  let h : Over.mk g₀ ⟶ tensorPow (Over.mk f) m := tensorPow.lift m g'
  IsOpenImmersion.lift (ι f m) h.left <| by
    rintro _ ⟨t, rfl⟩
    rw [range_ι, SetLike.mem_coe, mem_distinctFiberPowerOpens_iff]
    intro i j hij
    have hp : h.left ≫ fiberPowerPairProj f m i j =
        pullback.lift (g i) (g j) (by rw [hg i, hg j]) := by
      apply pullback.hom_ext
      · simpa only [Category.assoc, fiberPowerPairProj_fst, pullback.lift_fst, h, g',
          Over.comp_left, Over.homMk_left] using
          tensorPow.lift_left_comp_π_left m g' i
      · simpa only [Category.assoc, fiberPowerPairProj_snd, pullback.lift_snd, h, g',
          Over.comp_left, Over.homMk_left] using
          tensorPow.lift_left_comp_π_left m g' j
    rw [← Scheme.Hom.comp_apply, hp]; exact hdisj t i j hij

/-- The lift to `distinctFiberPower f m` followed by `ι` recovers the tuple lift. -/
@[reassoc (attr := simp)] theorem lift_ι {T : Scheme.{u}} (m : ℕ) (g₀ : T ⟶ X)
    (g : Fin m → (T ⟶ Y)) (hg : ∀ i, g i ≫ f = g₀) (hdisj) :
    lift f m g₀ g hg hdisj ≫ ι f m = (tensorPow.lift m (X := Over.mk f) (T := Over.mk g₀)
      fun i ↦ Over.homMk (g i) (hg i)).left := IsOpenImmersion.lift_fac _ _ _

/-- The lift to `distinctFiberPower f m` lies over `g₀`. -/
@[reassoc (attr := simp)] theorem lift_toBase {T : Scheme.{u}} (m : ℕ) (g₀ : T ⟶ X)
    (g : Fin m → (T ⟶ Y)) (hg : ∀ i, g i ≫ f = g₀) (hdisj) :
    lift f m g₀ g hg hdisj ≫ toBase f m = g₀ := by
  rw [toBase, lift_ι_assoc]
  exact Over.w (tensorPow.lift m (X := Over.mk f) (T := Over.mk g₀) fun i ↦ Over.homMk (g i) (hg i))

/-- Projecting a lift to the `i`-th coordinate recovers `g i`. -/
@[reassoc (attr := simp)] theorem lift_proj {T : Scheme.{u}} (m : ℕ) (g₀ : T ⟶ X)
    (g : Fin m → (T ⟶ Y)) (hg : ∀ i, g i ≫ f = g₀) (hdisj) (i : Fin m) :
    lift f m g₀ g hg hdisj ≫ proj f m i = g i := by
  rw [proj, lift_ι_assoc]
  simpa only [Over.homMk_left] using
    (tensorPow.lift_left_comp_π_left m (X := Over.mk f) (T := Over.mk g₀)
      (fun i ↦ Over.homMk (g i) (hg i)) i)

/-- The `0`-th distinct fibre power is canonically isomorphic to the base `X`. -/
noncomputable def zeroIso : distinctFiberPower f 0 ≅ X where
  hom := toBase f 0
  inv := lift f 0 (𝟙 X) Fin.elim0 (fun i ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
  hom_inv_id := hom_ext f 0 (by simp) (fun i ↦ Fin.elim0 i)
  inv_hom_id := lift_toBase f 0 (𝟙 X) Fin.elim0 (fun i ↦ Fin.elim0 i) _

/-- The forward map of `zeroIso` is `toBase f 0`. -/
@[simp] theorem zeroIso_hom : (zeroIso f).hom = toBase f 0 := (rfl)

/-- The `1`-st distinct fibre power is canonically isomorphic to `Y`. -/
noncomputable def oneIso : distinctFiberPower f 1 ≅ Y where
  hom := proj f 1 0
  inv := lift f 1 f (fun _ ↦ 𝟙 Y) (fun _ ↦ Category.id_comp f)
    (fun _ i j hij ↦ absurd (Subsingleton.elim i j) hij)
  hom_inv_id := hom_ext_of_neZero f 1 fun i ↦ by
    rw [Subsingleton.elim i 0, Category.assoc, lift_proj, Category.comp_id, Category.id_comp]
  inv_hom_id := lift_proj f 1 f (fun _ ↦ 𝟙 Y) _ _ 0

/-- The forward map of `oneIso` is the unique coordinate projection `proj f 1 0`. -/
@[simp] theorem oneIso_hom : (oneIso f).hom = proj f 1 0 := (rfl)

/-- Contravariant functoriality of `distinctFiberPower` along an injection `a : Fin k ↪ Fin m`. -/
noncomputable def mapEmb {k m : ℕ} (a : Fin k ↪ Fin m) :
    distinctFiberPower f m ⟶ distinctFiberPower f k :=
  lift f k (toBase f m) (fun i ↦ proj f m (a i)) (fun i ↦ proj_comp f m (a i)) fun t i j hij ↦ by
    rw [lift_proj_pair_eq, Scheme.Hom.comp_apply]
    exact fiberPowerPairProj_notMem_range_diagonal f m t (a.injective.ne hij)

/-- The `i`-th coordinate of `mapEmb f a` is `proj f m (a i)`. -/
@[reassoc (attr := simp)] theorem mapEmb_proj {k m : ℕ} (a : Fin k ↪ Fin m) (i : Fin k) :
    mapEmb f a ≫ proj f k i = proj f m (a i) := lift_proj _ _ _ _ _ _ _

/-- `mapEmb f a` lies over the base `X`. -/
@[reassoc (attr := simp)] theorem mapEmb_toBase {k m : ℕ} (a : Fin k ↪ Fin m) :
    mapEmb f a ≫ toBase f k = toBase f m := lift_toBase _ _ _ _ _ _

/-- `mapEmb f a` commutes with `ι` and coordinate selection on fibre powers. -/
@[reassoc (attr := simp)]
theorem mapEmb_ι {k m : ℕ} (a : Fin k ↪ Fin m) :
    mapEmb f a ≫ ι f k =
      ι f m ≫ (tensorPow.lift k fun i ↦ tensorPow.π (Over.mk f) m (a i)).left := by
  let reindex : tensorPow (Over.mk f) m ⟶ tensorPow (Over.mk f) k :=
    tensorPow.lift k fun i ↦ tensorPow.π (Over.mk f) m (a i)
  apply tensorPow.left_hom_ext
  · rw [Category.assoc, Category.assoc, Over.w reindex, ← toBase_def, ← toBase_def, mapEmb_toBase]
  · intro i
    have hr : reindex.left ≫ (tensorPow.π (Over.mk f) k i).left =
        (tensorPow.π (Over.mk f) m (a i)).left :=
      tensorPow.lift_left_comp_π_left k
        (fun j ↦ tensorPow.π (Over.mk f) m (a j)) i
    rw [Category.assoc, Category.assoc, hr, ← proj_def, ← proj_def, mapEmb_proj]

/-- The identity embedding induces the identity morphism on `distinctFiberPower`. -/
@[simp] theorem mapEmb_refl (m : ℕ) : mapEmb f (Function.Embedding.refl (Fin m)) = 𝟙 _ :=
  hom_ext f m (by simp) (by simp)

/-- Composition of embeddings corresponds contravariantly to composition of `mapEmb`. -/
@[reassoc (attr := simp)] theorem mapEmb_trans {j k m : ℕ} (a : Fin j ↪ Fin k) (b : Fin k ↪ Fin m) :
    mapEmb f b ≫ mapEmb f a = mapEmb f (a.trans b) := hom_ext f j (by simp) (by simp)

/-- Forgetting the last branch maps `distinctFiberPower f (m + 1)` to `distinctFiberPower f m`. -/
noncomputable def forgetLast (m : ℕ) : distinctFiberPower f (m + 1) ⟶ distinctFiberPower f m :=
  mapEmb f Fin.castSuccEmb

/-- Forgetting the `i`-th branch maps `distinctFiberPower f (m + 1)` to `distinctFiberPower f m`. -/
noncomputable def forgetAt {m : ℕ} (i : Fin (m + 1)) :
    distinctFiberPower f (m + 1) ⟶ distinctFiberPower f m := mapEmb f (Fin.succAboveEmb i)

theorem forgetLast_def (m : ℕ) : forgetLast f m = mapEmb f Fin.castSuccEmb := (rfl)

theorem forgetAt_def {m : ℕ} (i : Fin (m + 1)) :
    forgetAt f i = mapEmb f (Fin.succAboveEmb i) := (rfl)

/-- Forgetting the last coordinate preserves all earlier coordinates. -/
@[reassoc (attr := simp)] theorem forgetLast_proj (m : ℕ) (k : Fin m) :
    forgetLast f m ≫ proj f m k = proj f (m + 1) k.castSucc :=
  mapEmb_proj f _ k

/-- Deleting the last coordinate preserves the base point. -/
@[reassoc (attr := simp)] theorem forgetLast_toBase (m : ℕ) :
    forgetLast f m ≫ toBase f m = toBase f (m + 1) := mapEmb_toBase f _

/-- Coordinates after deleting the specified position skip that position. -/
@[reassoc (attr := simp)] theorem forgetAt_proj {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    forgetAt f i ≫ proj f m k = proj f (m + 1) (i.succAbove k) :=
  mapEmb_proj f _ k

/-- Deleting a specified coordinate preserves the base point. -/
@[reassoc (attr := simp)] theorem forgetAt_toBase {m : ℕ} (i : Fin (m + 1)) :
    forgetAt f i ≫ toBase f m = toBase f (m + 1) := mapEmb_toBase f _

section Congr

private lemma congrIso_hom_disj {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    (e : Y ≅ Y') (he : e.hom ≫ f' = f) (m : ℕ) (t : distinctFiberPower f m)
    (i j : Fin m) (hij : i ≠ j) :
    pullback.lift (proj f m i ≫ e.hom) (proj f m j ≫ e.hom)
      (by simp [he, proj_comp]) t ∉ Set.range (pullback.diagonal f') := by
  let p := pullback.map f' f' f f e.inv e.inv (𝟙 X)
    (by rw [Category.comp_id, ← he, Iso.inv_hom_id_assoc])
    (by rw [Category.comp_id, ← he, Iso.inv_hom_id_assoc])
  have hp_diag : pullback.diagonal f' ≫ p = e.inv ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp [p]
  have hp_pair : pullback.lift (proj f m i ≫ e.hom) (proj f m j ≫ e.hom)
      (by simp [he, proj_comp]) ≫ p = ι f m ≫ fiberPowerPairProj f m i j := by
    apply pullback.hom_ext <;> simp [p, proj]
  rintro ⟨z, hz⟩
  refine fiberPowerPairProj_notMem_range_diagonal f m t hij ⟨e.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hp_diag, Scheme.Hom.comp_apply, hz,
    ← Scheme.Hom.comp_apply, hp_pair, Scheme.Hom.comp_apply]

/-- An isomorphism of schemes over `X` induces an isomorphism of their ordered distinct fibre
powers over `X`. -/
noncomputable def congrIso {Y' : Scheme.{u}} {f' : Y' ⟶ X} [IsSeparated f']
    (e : Y ≅ Y') (he : e.hom ≫ f' = f) (m : ℕ) :
    distinctFiberPower f m ≅ distinctFiberPower f' m where
  hom := lift f' m (toBase f m) (fun i ↦ proj f m i ≫ e.hom)
    (fun i ↦ by rw [Category.assoc, he, proj_comp]) (congrIso_hom_disj f e he m)
  inv := lift f m (toBase f' m) (fun i ↦ proj f' m i ≫ e.inv)
    (fun i ↦ by rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, proj_comp])
    (congrIso_hom_disj f' e.symm (by rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]) m)
  hom_inv_id := hom_ext f m (by simp) fun i ↦ by simp
  inv_hom_id := hom_ext f' m (by simp) fun i ↦ by simp

/-- `congrIso` lies over `X`. -/
@[reassoc (attr := simp)] theorem congrIso_hom_toBase {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    [IsSeparated f'] (e : Y ≅ Y') (he : e.hom ≫ f' = f) (m : ℕ) :
    (congrIso f e he m).hom ≫ toBase f' m = toBase f m :=
  lift_toBase _ _ _ _ _ (congrIso_hom_disj f e he m)

/-- Each coordinate of `congrIso.hom` is composed with `e.hom`. -/
@[reassoc (attr := simp)] theorem congrIso_hom_proj {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    [IsSeparated f'] (e : Y ≅ Y') (he : e.hom ≫ f' = f) (m : ℕ) (i : Fin m) :
    (congrIso f e he m).hom ≫ proj f' m i = proj f m i ≫ e.hom :=
  lift_proj _ _ _ _ _ (congrIso_hom_disj f e he m) i

/-- `congrIso.inv` lies over `X`. -/
@[reassoc (attr := simp)] theorem congrIso_inv_toBase {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    [IsSeparated f'] (e : Y ≅ Y') (he : e.hom ≫ f' = f) (m : ℕ) :
    (congrIso f e he m).inv ≫ toBase f m = toBase f' m :=
  lift_toBase _ _ _ _ _ (congrIso_hom_disj f' e.symm
    (by rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]) m)

/-- Each coordinate of `congrIso.inv` is composed with `e.inv`. -/
@[reassoc (attr := simp)] theorem congrIso_inv_proj {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    [IsSeparated f'] (e : Y ≅ Y') (he : e.hom ≫ f' = f) (m : ℕ) (i : Fin m) :
    (congrIso f e he m).inv ≫ proj f m i = proj f' m i ≫ e.inv :=
  lift_proj _ _ _ _ _ (congrIso_hom_disj f' e.symm
    (by rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]) m) i

/-- `congrIso` commutes with `mapEmb`. -/
@[reassoc (attr := simp)] theorem mapEmb_congrIso_hom {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    [IsSeparated f'] (e : Y ≅ Y') (he : e.hom ≫ f' = f) {k m : ℕ} (a : Fin k ↪ Fin m) :
    mapEmb f a ≫ (congrIso f e he k).hom = (congrIso f e he m).hom ≫ mapEmb f' a :=
  hom_ext f' k (by simp) fun i ↦ by simp

/-- `congrIso` commutes with `forgetLast`. -/
@[reassoc (attr := simp)] theorem forgetLast_congrIso_hom {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    [IsSeparated f'] (e : Y ≅ Y') (he : e.hom ≫ f' = f) (m : ℕ) :
    forgetLast f m ≫ (congrIso f e he m).hom = (congrIso f e he (m + 1)).hom ≫ forgetLast f' m := by
  simpa only [forgetLast_def] using mapEmb_congrIso_hom f e he Fin.castSuccEmb

/-- `congrIso` commutes with `forgetAt`. -/
@[reassoc (attr := simp)] theorem forgetAt_congrIso_hom {Y' : Scheme.{u}} {f' : Y' ⟶ X}
    [IsSeparated f'] (e : Y ≅ Y') (he : e.hom ≫ f' = f) {m : ℕ} (i : Fin (m + 1)) :
    forgetAt f i ≫ (congrIso f e he m).hom = (congrIso f e he (m + 1)).hom ≫ forgetAt f' i := by
  simpa only [forgetAt_def] using mapEmb_congrIso_hom f e he (Fin.succAboveEmb i)

end Congr

/-- For `m = 0`, forgetting the last branch recovers `f : Y ⟶ X` via `zeroIso` and `oneIso`. -/
@[reassoc]
theorem forgetLast_zero_comp_zeroIso_hom :
    forgetLast f 0 ≫ (zeroIso f).hom = (oneIso f).hom ≫ f := by simp [forgetLast]

/-- A positive fibre power of an empty source has no points. -/
theorem isEmpty_of_isEmpty [IsEmpty Y] {m : ℕ} (hm : 0 < m) :
    IsEmpty (distinctFiberPower f m) :=
  ⟨fun x ↦ isEmptyElim (proj f m ⟨0, hm⟩ x)⟩

private lemma mapEmb_perm_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    mapEmb f σ.toEmbedding ≫ mapEmb f τ.toEmbedding = mapEmb f (σ * τ).toEmbedding := by
  rw [mapEmb_trans, Equiv.Perm.mul_def, Equiv.trans_toEmbedding]

private lemma mapEmb_perm_one (m : ℕ) :
    mapEmb f (1 : Equiv.Perm (Fin m)).toEmbedding = 𝟙 _ :=
  mapEmb_refl f m

/-- The permutation action of `Equiv.Perm (Fin m)` on `distinctFiberPower f m` over `X`. -/
noncomputable def permAction (m : ℕ) : Equiv.Perm (Fin m) →* Aut (distinctFiberPower f m) where
  toFun σ := Aut.of
    { hom := mapEmb f σ⁻¹.toEmbedding
      inv := mapEmb f σ.toEmbedding
      hom_inv_id := by rw [mapEmb_perm_mul, inv_mul_cancel, mapEmb_perm_one]
      inv_hom_id := by rw [mapEmb_perm_mul, mul_inv_cancel, mapEmb_perm_one] }
  map_one' := by
    apply Aut.ext; apply Iso.ext
    simpa only [Aut.one_asIso, Iso.refl_hom, inv_one] using mapEmb_perm_one f m
  map_mul' σ τ := by
    apply Aut.ext; apply Iso.ext
    simp only [Aut.mul_asIso, Iso.trans_hom, mapEmb_perm_mul, mul_inv_rev]

/-- The underlying morphism of `permAction f m σ` is `mapEmb f σ⁻¹.toEmbedding`. -/
@[simp] theorem permAction_asIso_hom (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permAction f m σ).asIso.hom = mapEmb f σ⁻¹.toEmbedding := (rfl)

/-- Permutations preserve the structure morphism to `X`. -/
@[reassoc] theorem permAction_comp_toBase (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permAction f m σ).asIso.hom ≫ toBase f m = toBase f m := by simp [permAction_asIso_hom]

/-- The permutation action commutes with `ι` and `tensorPowPermAction`. -/
@[reassoc] theorem permAction_comp_ι (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (permAction f m σ).asIso.hom ≫ ι f m = ι f m ≫ (tensorPowPermAction f m σ).asIso.hom := by
  rw [permAction_asIso_hom, mapEmb_ι, tensorPowPermAction_asIso_hom]
  congr 2; exact tensorPow.hom_ext m _ _ fun i ↦ by simp

/-- **Freeness of the permutation action.** If a nontrivial permutation fixes a morphism
`g : T ⟶ distinctFiberPower f m`, then `T` is empty. -/
theorem isEmpty_of_comp_permAction_eq {T : Scheme.{u}} (m : ℕ) {σ : Equiv.Perm (Fin m)}
    (hσ : σ ≠ 1) (g : T ⟶ distinctFiberPower f m)
    (hg : g ≫ (permAction f m σ).asIso.hom = g) : IsEmpty T := by
  have ⟨i, hi⟩ : ∃ i : Fin m, σ⁻¹ i ≠ i := by
    by_contra hall; push Not at hall; exact hσ (inv_eq_one.mp (Equiv.ext hall))
  have heq : g ≫ proj f m (σ⁻¹ i) = g ≫ proj f m i := by
    calc g ≫ proj f m (σ⁻¹ i) = g ≫ (permAction f m σ).asIso.hom ≫ proj f m i := by simp
      _ = g ≫ proj f m i := by rw [← Category.assoc, hg]
  refine ⟨fun t ↦ ?_⟩
  have hdiag : (g ≫ ι f m) ≫ fiberPowerPairProj f m (σ⁻¹ i) i =
      (g ≫ proj f m i) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, fiberPowerPairProj_fst, pullback.diagonal_fst, Category.comp_id,
        proj] using heq
    · simp [proj]
  exact fiberPowerPairProj_notMem_range_diagonal f m (g t) hi ⟨(g ≫ proj f m i) t, by
    simpa only [← Scheme.Hom.comp_apply] using congrArg (fun k : T ⟶ pullback f f ↦ k t) hdiag.symm⟩

/-- For every nontrivial permutation `σ`, the fixed-point equalizer is empty. -/
theorem isEmpty_equalizer_permAction (m : ℕ) {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    IsEmpty ↑(equalizer (permAction f m σ).asIso.hom (𝟙 _)) :=
  isEmpty_of_comp_permAction_eq f m hσ (equalizer.ι _ _) (by
    simpa only [Category.comp_id] using equalizer.condition (permAction f m σ).asIso.hom (𝟙 _))

section FiniteUnramified

variable [FormallyUnramified f]

/-- For a finite unramified morphism `f`, `distinctFiberPower.toBase f m` is finite. -/
instance isFinite_toBase [IsFinite f] (m : ℕ) : IsFinite (toBase f m) :=
  MorphismProperty.comp_mem @IsFinite _ _ (inferInstance : IsFinite (ι f m))
    (tensorPow_hom_of_hom (P := @IsFinite) (X := Over.mk f) (by simpa only [Over.mk_hom]) m)

/-- Formal unramifiedness passes to distinct fibre powers. -/
instance formallyUnramified_toBase (m : ℕ) : FormallyUnramified (toBase f m) :=
  MorphismProperty.comp_mem @FormallyUnramified _ _ (inferInstance : FormallyUnramified (ι f m))
    (tensorPow_hom_of_hom (P := @FormallyUnramified) (X := Over.mk f)
      (by simpa only [Over.mk_hom]) m)

/-- For an unramified morphism `f`, `distinctFiberPower.toBase f m` is unramified. -/
instance unramified_toBase [LocallyOfFiniteType f] (m : ℕ) : Unramified (toBase f m) where
  toLocallyOfFiniteType := MorphismProperty.comp_mem @LocallyOfFiniteType _ _
    (inferInstance : LocallyOfFiniteType (ι f m))
    (tensorPow_hom_of_hom (P := @LocallyOfFiniteType) (X := Over.mk f)
      (by simpa only [Over.mk_hom]) m)

/-- For a finite unramified morphism `f`, every `mapEmb f a` is finite. -/
instance isFinite_mapEmb [IsFinite f] {k m : ℕ} (a : Fin k ↪ Fin m) : IsFinite (mapEmb f a) :=
  MorphismProperty.of_postcomp (W := @IsFinite) (W' := @IsSeparated) (mapEmb f a) (toBase f k)
    (inferInstanceAs (IsSeparated (toBase f k))) (by rw [mapEmb_toBase]; infer_instance)

/-- For an unramified morphism `f`, every `mapEmb f a` is unramified. -/
instance unramified_mapEmb [LocallyOfFiniteType f] {k m : ℕ} (a : Fin k ↪ Fin m) :
    Unramified (mapEmb f a) :=
  have : Unramified (mapEmb f a ≫ toBase f k) := by rw [mapEmb_toBase]; infer_instance
  Unramified.of_comp (mapEmb f a) (toBase f k)

end FiniteUnramified

section BaseChange

variable {X' : Scheme.{u}} (g : X' ⟶ X)

private lemma baseChangeIso_hom_disj (m : ℕ) (t : distinctFiberPower (pullback.snd f g) m)
    (i j : Fin m) (hij : i ≠ j) :
    pullback.lift (proj (pullback.snd f g) m i ≫ pullback.fst f g)
      (proj (pullback.snd f g) m j ≫ pullback.fst f g)
      (by simp [pullback.condition]) t ∉
      Set.range (pullback.diagonal f) := fun hmem ↦ by
  have hdiag := (Scheme.Pullback.mem_range_diagonal_baseChange_iff f g (proj (pullback.snd f g) m i)
    (proj (pullback.snd f g) m j) (proj_comp _ m i) (proj_comp _ m j) t).mpr hmem
  rw [lift_proj_pair_eq, Scheme.Hom.comp_apply] at hdiag
  exact fiberPowerPairProj_notMem_range_diagonal (pullback.snd f g) m t hij hdiag

private noncomputable abbrev baseChangeProj (m : ℕ) (i : Fin m) :
    pullback (toBase f m) g ⟶ pullback f g :=
  pullback.lift (pullback.fst (toBase f m) g ≫ proj f m i) (pullback.snd (toBase f m) g)
    (by simp [pullback.condition])

private lemma baseChangeIso_inv_disj (m : ℕ) (t : ↑(pullback (toBase f m) g))
    (i j : Fin m) (hij : i ≠ j) :
    pullback.lift
      (baseChangeProj f g m i)
      (baseChangeProj f g m j)
      (by simp only [baseChangeProj, pullback.lift_snd]) t ∉
      Set.range (pullback.diagonal (pullback.snd f g)) := fun hmem ↦ by
  have hmem' := (Scheme.Pullback.mem_range_diagonal_baseChange_iff f g
    (baseChangeProj f g m i) (baseChangeProj f g m j)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) t).mp hmem
  have hfac : pullback.lift
      (baseChangeProj f g m i ≫ pullback.fst f g)
      (baseChangeProj f g m j ≫ pullback.fst f g)
      (by simp [baseChangeProj, pullback.condition]) =
      pullback.fst (toBase f m) g ≫ ι f m ≫ fiberPowerPairProj f m i j := by
    apply pullback.hom_ext <;> simp [baseChangeProj, proj]
  rw [hfac, Scheme.Hom.comp_apply] at hmem'
  exact fiberPowerPairProj_notMem_range_diagonal f m (pullback.fst (toBase f m) g t) hij hmem'

/-- **Base change of distinct fibre powers.** Formation of `distinctFiberPower f m` commutes with
arbitrary base change `g : X' ⟶ X`. -/
noncomputable def baseChangeIso (m : ℕ) :
    distinctFiberPower (pullback.snd f g) m ≅ pullback (toBase f m) g where
  hom := pullback.lift
    (lift f m (toBase (pullback.snd f g) m ≫ g)
      (fun i ↦ proj (pullback.snd f g) m i ≫ pullback.fst f g)
      (fun i ↦ by simp [pullback.condition])
      (baseChangeIso_hom_disj f g m))
    (toBase (pullback.snd f g) m) (lift_toBase _ _ _ _ _ _)
  inv := lift (pullback.snd f g) m (pullback.snd (toBase f m) g)
    (baseChangeProj f g m)
    (fun i ↦ pullback.lift_snd _ _ _) (baseChangeIso_inv_disj f g m)
  hom_inv_id := hom_ext (pullback.snd f g) m (by simp) fun i ↦ by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply hom_ext f m <;> simp [pullback.condition]
    · simp

/-- The second projection of `baseChangeIso` is the structure map to `X'`. -/
@[reassoc (attr := simp)] theorem baseChangeIso_hom_snd (m : ℕ) :
    (baseChangeIso f g m).hom ≫ pullback.snd (toBase f m) g = toBase (pullback.snd f g) m :=
  pullback.lift_snd _ _ _

/-- Composing `baseChangeIso` with `pullback.fst` and `proj` yields `proj ≫ pullback.fst`. -/
@[reassoc (attr := simp)] theorem baseChangeIso_hom_fst_proj (m : ℕ) (i : Fin m) :
    (baseChangeIso f g m).hom ≫ pullback.fst (toBase f m) g ≫ proj f m i =
      proj (pullback.snd f g) m i ≫ pullback.fst f g := by
  rw [baseChangeIso, ← Category.assoc, pullback.lift_fst, lift_proj]

/-- The inverse base change comparison is over the changed base. -/
@[reassoc (attr := simp)] theorem baseChangeIso_inv_toBase (m : ℕ) :
    (baseChangeIso f g m).inv ≫ toBase (pullback.snd f g) m = pullback.snd (toBase f m) g :=
  by rw [baseChangeIso, lift_toBase]

/-- Each coordinate of the inverse comparison is the pullback of that coordinate. -/
@[reassoc (attr := simp)] theorem baseChangeIso_inv_proj (m : ℕ) (i : Fin m) :
    (baseChangeIso f g m).inv ≫ proj (pullback.snd f g) m i =
      pullback.lift (pullback.fst (toBase f m) g ≫ proj f m i) (pullback.snd (toBase f m) g)
        (by rw [Category.assoc, proj_comp, pullback.condition]) :=
  by rw [baseChangeIso, lift_proj]

/-- `baseChangeIso` commutes with `mapEmb`. -/
@[reassoc (attr := simp)] theorem mapEmb_baseChangeIso_hom {k m : ℕ} (a : Fin k ↪ Fin m) :
    mapEmb (pullback.snd f g) a ≫ (baseChangeIso f g k).hom =
      (baseChangeIso f g m).hom ≫
        pullback.map (toBase f m) g (toBase f k) g (mapEmb f a) (𝟙 _) (𝟙 _)
          (by simp) (by simp) := by
  apply pullback.hom_ext
  · apply hom_ext f k
    · simp [pullback.condition]
    · simp
  · simp

/-- `baseChangeIso` commutes with `forgetLast`. -/
@[reassoc (attr := simp)] theorem forgetLast_baseChangeIso_hom (m : ℕ) :
    forgetLast (pullback.snd f g) m ≫ (baseChangeIso f g m).hom =
      (baseChangeIso f g (m + 1)).hom ≫
        pullback.map (toBase f (m + 1)) g (toBase f m) g (forgetLast f m) (𝟙 _) (𝟙 _)
          (by simp) (by simp) := by
  simpa only [forgetLast_def] using mapEmb_baseChangeIso_hom f g Fin.castSuccEmb

/-- `baseChangeIso` commutes with `forgetAt`. -/
@[reassoc (attr := simp)] theorem forgetAt_baseChangeIso_hom {m : ℕ} (i : Fin (m + 1)) :
    forgetAt (pullback.snd f g) i ≫ (baseChangeIso f g m).hom =
      (baseChangeIso f g (m + 1)).hom ≫
        pullback.map (toBase f (m + 1)) g (toBase f m) g (forgetAt f i) (𝟙 _) (𝟙 _)
          (by simp) (by simp) := by
  simpa only [forgetAt_def] using mapEmb_baseChangeIso_hom f g (Fin.succAboveEmb i)

end BaseChange

end distinctFiberPower

end TauCeti.AlgebraicGeometry
