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

/-!
# Distinct fibre powers of separated morphisms

For a separated morphism of schemes `f : Y ⟶ X` and a natural number `m`, the *ordered distinct
`m`-th fibre power* `TauCeti.AlgebraicGeometry.distinctFiberPower f m` is the open subscheme of
the `m`-fold fibre power `(tensorPow (Over.mk f) m).left` obtained by removing the ranges of all
partial diagonals `Δ_{i,j}` for `i ≠ j`. For `m = 0` it is `X`, and for `m = 1` it is `Y`.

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

/-- No point of `distinctFiberPower f m` maps to the diagonal under distinct projections. -/
theorem pairProj_notMem_range_diagonal (m : ℕ) (x : distinctFiberPower f m) {i j : Fin m}
    (hij : i ≠ j) :
    fiberPowerPairProj f m i j (ι f m x) ∉ Set.range (pullback.diagonal f) :=
  (mem_distinctFiberPowerOpens_iff f m (ι f m x)).mp
    (by rw [← SetLike.mem_coe, ← range_ι]; exact ⟨x, rfl⟩) i j hij

private lemma lift_proj_pair_eq (m : ℕ) (i j : Fin m) :
    pullback.lift (proj f m i) (proj f m j) (by rw [proj_comp, proj_comp]) =
      ι f m ≫ fiberPowerPairProj f m i j := by apply pullback.hom_ext <;> simp [proj]

/-- Morphisms into `distinctFiberPower f m` are determined by their base and projections. -/
theorem hom_ext {T : Scheme.{u}} (m : ℕ) {a b : T ⟶ distinctFiberPower f m}
    (hbase : a ≫ toBase f m = b ≫ toBase f m)
    (hproj : ∀ i : Fin m, a ≫ proj f m i = b ≫ proj f m i) : a = b := by
  rw [← cancel_mono (ι f m)]
  let a' : Over.mk (a ≫ toBase f m) ⟶ tensorPow (Over.mk f) m :=
    Over.homMk (a ≫ ι f m) (by rw [Category.assoc]; rfl)
  let b' : Over.mk (a ≫ toBase f m) ⟶ tensorPow (Over.mk f) m :=
    Over.homMk (b ≫ ι f m) (by rw [Category.assoc]; exact hbase.symm)
  exact congrArg CommaMorphism.left (tensorPow.hom_ext m a' b' fun i ↦ by
    apply Over.OverMorphism.ext
    simpa only [a', b', Over.comp_left, Over.homMk_left, Category.assoc] using
      (by simpa only [proj] using hproj i))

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
          congrArg CommaMorphism.left (tensorPow.lift_comp_π m g' i)
      · simpa only [Category.assoc, fiberPowerPairProj_snd, pullback.lift_snd, h, g',
          Over.comp_left, Over.homMk_left] using
          congrArg CommaMorphism.left (tensorPow.lift_comp_π m g' j)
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
  simpa only [Over.comp_left, Over.homMk_left] using congrArg CommaMorphism.left
    (tensorPow.lift_comp_π m (X := Over.mk f) (T := Over.mk g₀)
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
    exact pairProj_notMem_range_diagonal f m t (a.injective.ne hij)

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
  let lhs : Over.mk (toBase f m) ⟶ tensorPow (Over.mk f) k :=
    Over.homMk (mapEmb f a ≫ ι f k) (by rw [Category.assoc]; exact mapEmb_toBase f a)
  let rhs : Over.mk (toBase f m) ⟶ tensorPow (Over.mk f) k :=
    Over.homMk (ι f m ≫ reindex.left) (by rw [Category.assoc, Over.w reindex]; rfl)
  exact congrArg CommaMorphism.left (tensorPow.hom_ext k lhs rhs fun i ↦ by
    apply Over.OverMorphism.ext
    have hr : reindex.left ≫ (tensorPow.π (Over.mk f) k i).left =
        (tensorPow.π (Over.mk f) m (a i)).left :=
      congrArg CommaMorphism.left (tensorPow.lift_comp_π k
        (fun j ↦ tensorPow.π (Over.mk f) m (a j)) i)
    simp only [lhs, rhs, Over.comp_left, Over.homMk_left, Category.assoc, hr]
    exact mapEmb_proj f a i)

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

/-- For `m = 0`, forgetting the last branch recovers `f : Y ⟶ X` via `zeroIso` and `oneIso`. -/
@[reassoc]
theorem forgetLast_zero_comp_zeroIso_hom :
    forgetLast f 0 ≫ (zeroIso f).hom = (oneIso f).hom ≫ f := by simp [forgetLast]

/-- The permutation action of `Equiv.Perm (Fin m)` on `distinctFiberPower f m` over `X`. -/
noncomputable def permAction (m : ℕ) : Equiv.Perm (Fin m) →* Aut (distinctFiberPower f m) where
  toFun σ := Aut.of
    { hom := mapEmb f σ⁻¹.toEmbedding
      inv := mapEmb f σ.toEmbedding
      hom_inv_id := by
        have h : σ.toEmbedding.trans σ⁻¹.toEmbedding = Function.Embedding.refl (Fin m) := by
          ext i; simp
        rw [mapEmb_trans, h, mapEmb_refl]
      inv_hom_id := by
        have h : σ⁻¹.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl (Fin m) := by
          ext i; simp
        rw [mapEmb_trans, h, mapEmb_refl] }
  map_one' := by
    apply Aut.ext; apply Iso.ext
    have h1 : (1 : Equiv.Perm (Fin m))⁻¹.toEmbedding = Function.Embedding.refl (Fin m) := by
      ext i; simp
    simpa only [Aut.one_asIso, Iso.refl_hom, h1] using mapEmb_refl f m
  map_mul' σ τ := by
    apply Aut.ext; apply Iso.ext
    simp only [Aut.mul_asIso, Iso.trans_hom, mapEmb_trans, mul_inv_rev]; rfl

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
  exact pairProj_notMem_range_diagonal f m (g t) hi ⟨(g ≫ proj f m i) t, by
    simpa only [← Scheme.Hom.comp_apply] using congrArg (fun k : T ⟶ pullback f f ↦ k t) hdiag.symm⟩

/-- For every nontrivial permutation `σ`, the fixed-point equalizer is empty. -/
theorem isEmpty_equalizer_permAction (m : ℕ) {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    IsEmpty ↑(equalizer (permAction f m σ).asIso.hom (𝟙 _)) :=
  isEmpty_of_comp_permAction_eq f m hσ (equalizer.ι _ _) (by
    simpa only [Category.comp_id] using equalizer.condition (permAction f m σ).asIso.hom (𝟙 _))

section FiniteUnramified

variable [IsFinite f] [FormallyUnramified f]

/-- For a finite unramified morphism `f`, `distinctFiberPower.toBase f m` is finite. -/
instance isFinite_toBase (m : ℕ) : IsFinite (toBase f m) :=
  MorphismProperty.comp_mem @IsFinite _ _ (inferInstance : IsFinite (ι f m))
    (tensorPow_hom_of_hom (P := @IsFinite) (X := Over.mk f) (by simpa only [Over.mk_hom]) m)

/-- For a finite unramified morphism `f`, `distinctFiberPower.toBase f m` is formally unramified. -/
instance formallyUnramified_toBase (m : ℕ) : FormallyUnramified (toBase f m) :=
  MorphismProperty.comp_mem @FormallyUnramified _ _ (inferInstance : FormallyUnramified (ι f m))
    (tensorPow_hom_of_hom (P := @FormallyUnramified) (X := Over.mk f)
      (by simpa only [Over.mk_hom]) m)

/-- For a finite unramified morphism `f`, `distinctFiberPower.toBase f m` is unramified. -/
instance unramified_toBase (m : ℕ) : Unramified (toBase f m) where

/-- For a finite unramified morphism `f`, every `mapEmb f a` is finite. -/
instance isFinite_mapEmb {k m : ℕ} (a : Fin k ↪ Fin m) : IsFinite (mapEmb f a) :=
  MorphismProperty.of_postcomp (W := @IsFinite) (W' := @IsSeparated) (mapEmb f a) (toBase f k)
    (inferInstanceAs (IsSeparated (toBase f k))) (by rw [mapEmb_toBase]; infer_instance)

/-- For a finite unramified morphism `f`, every `mapEmb f a` is unramified. -/
instance unramified_mapEmb {k m : ℕ} (a : Fin k ↪ Fin m) : Unramified (mapEmb f a) :=
  have : Unramified (mapEmb f a ≫ toBase f k) := by rw [mapEmb_toBase]; infer_instance
  Unramified.of_comp (mapEmb f a) (toBase f k)

end FiniteUnramified

section BaseChange

variable {X' : Scheme.{u}} (g : X' ⟶ X)

omit [IsSeparated f] in
private lemma isPullback_diagonal_baseChange :
    IsPullback (pullback.diagonal (pullback.snd f g)) (pullback.fst f g)
      (pullback.map (pullback.snd f g) (pullback.snd f g) f f (pullback.fst f g) (pullback.fst f g)
        g pullback.condition.symm pullback.condition.symm) (pullback.diagonal f) := by
  refine IsPullback.of_isLimit' ⟨by apply pullback.hom_ext <;> simp⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ pullback.fst _ _) ?_ ?_ ?_
  · intro s; apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      apply pullback.hom_ext
      · have h1 := congrArg (· ≫ pullback.fst f f) s.condition
        have h2 := congrArg (· ≫ pullback.snd f f) s.condition
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h1 h2
        simpa only [Category.assoc] using h1.trans h2.symm
      · simpa only [Category.assoc] using congrArg (s.fst ≫ ·)
          (pullback.condition (f := pullback.snd f g) (g := pullback.snd f g))
  · intro s; simpa only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
      using congrArg (· ≫ pullback.fst f f) s.condition
  · intro s m hm _; simpa only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      using congrArg (· ≫ pullback.fst _ _) hm

omit [IsSeparated f] in
private lemma mem_range_diagonal_baseChange_iff {T : Scheme.{u}} {g₀ : T ⟶ X'}
    (a b : T ⟶ pullback f g) (ha : a ≫ pullback.snd f g = g₀) (hb : b ≫ pullback.snd f g = g₀)
    (t : T) :
    pullback.lift a b (by rw [ha, hb]) t ∈ Set.range (pullback.diagonal (pullback.snd f g)) ↔
      pullback.lift (a ≫ pullback.fst f g) (b ≫ pullback.fst f g)
        (by rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc, ← Category.assoc, ha, hb]) t ∈ Set.range (pullback.diagonal f) := by
  let φ := pullback.map (pullback.snd f g) (pullback.snd f g) f f
    (pullback.fst f g) (pullback.fst f g) g pullback.condition.symm pullback.condition.symm
  have hcomp : pullback.lift a b (by rw [ha, hb]) ≫ φ =
      pullback.lift (a ≫ pullback.fst f g) (b ≫ pullback.fst f g)
        (by rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          ← Category.assoc, ← Category.assoc, ha, hb]) := by apply pullback.hom_ext <;> simp [φ]
  rw [Scheme.Pullback.range_fst_of_isPullback (isPullback_diagonal_baseChange f g),
    Set.mem_preimage, ← Scheme.Hom.comp_apply, hcomp]

private lemma baseChangeIso_hom_disj (m : ℕ) (t : distinctFiberPower (pullback.snd f g) m)
    (i j : Fin m) (hij : i ≠ j) :
    pullback.lift (proj (pullback.snd f g) m i ≫ pullback.fst f g)
      (proj (pullback.snd f g) m j ≫ pullback.fst f g)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, proj_comp,
        Category.assoc, pullback.condition, ← Category.assoc, proj_comp]) t ∉
      Set.range (pullback.diagonal f) := fun hmem ↦ by
  have hdiag := (mem_range_diagonal_baseChange_iff f g (proj (pullback.snd f g) m i)
    (proj (pullback.snd f g) m j) (proj_comp _ m i) (proj_comp _ m j) t).mpr hmem
  rw [lift_proj_pair_eq, Scheme.Hom.comp_apply] at hdiag
  exact pairProj_notMem_range_diagonal (pullback.snd f g) m t hij hdiag

private lemma baseChangeIso_inv_disj (m : ℕ) (t : ↑(pullback (toBase f m) g))
    (i j : Fin m) (hij : i ≠ j) :
    pullback.lift
      (pullback.lift (pullback.fst (toBase f m) g ≫ proj f m i) (pullback.snd (toBase f m) g)
        (by rw [Category.assoc, proj_comp, pullback.condition]))
      (pullback.lift (pullback.fst (toBase f m) g ≫ proj f m j) (pullback.snd (toBase f m) g)
        (by rw [Category.assoc, proj_comp, pullback.condition]))
      (by simp only [pullback.lift_snd]) t ∉
      Set.range (pullback.diagonal (pullback.snd f g)) := fun hmem ↦ by
  have hmem' := (mem_range_diagonal_baseChange_iff f g _ _
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) t).mp hmem
  have hfac : pullback.lift
      (pullback.lift (pullback.fst (toBase f m) g ≫ proj f m i) (pullback.snd (toBase f m) g)
        (by rw [Category.assoc, proj_comp, pullback.condition]) ≫ pullback.fst f g)
      (pullback.lift (pullback.fst (toBase f m) g ≫ proj f m j) (pullback.snd (toBase f m) g)
        (by rw [Category.assoc, proj_comp, pullback.condition]) ≫ pullback.fst f g)
      (by simp [Category.assoc, proj_comp, pullback.condition]) =
      pullback.fst (toBase f m) g ≫ ι f m ≫ fiberPowerPairProj f m i j := by
    apply pullback.hom_ext <;> simp [proj]
  rw [hfac, Scheme.Hom.comp_apply] at hmem'
  exact pairProj_notMem_range_diagonal f m (pullback.fst (toBase f m) g t) hij hmem'

/-- **Base change of distinct fibre powers.** Formation of `distinctFiberPower f m` commutes with
arbitrary base change `g : X' ⟶ X`. -/
noncomputable def baseChangeIso (m : ℕ) :
    distinctFiberPower (pullback.snd f g) m ≅ pullback (toBase f m) g where
  hom := pullback.lift
    (lift f m (toBase (pullback.snd f g) m ≫ g)
      (fun i ↦ proj (pullback.snd f g) m i ≫ pullback.fst f g)
      (fun i ↦ by rw [Category.assoc, pullback.condition, ← Category.assoc, proj_comp])
      (baseChangeIso_hom_disj f g m))
    (toBase (pullback.snd f g) m) (lift_toBase _ _ _ _ _ _)
  inv := lift (pullback.snd f g) m (pullback.snd (toBase f m) g)
    (fun i ↦ pullback.lift (pullback.fst (toBase f m) g ≫ proj f m i) (pullback.snd (toBase f m) g)
      (by rw [Category.assoc, proj_comp, pullback.condition]))
    (fun i ↦ pullback.lift_snd _ _ _) (baseChangeIso_inv_disj f g m)
  hom_inv_id := hom_ext (pullback.snd f g) m (by simp) fun i ↦ by apply pullback.hom_ext <;> simp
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

end BaseChange

end distinctFiberPower

end TauCeti.AlgebraicGeometry
