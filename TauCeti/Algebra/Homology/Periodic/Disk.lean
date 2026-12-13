/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import TauCeti.Algebra.Homology.HomotopyCategory.Coproduct
public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.CategoryTheory.Exact.HomologicalComplex.Frobenius
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Data.ZMod.Basic

/-!
# Disks and contractible periodic complexes

For an object `B` of an additive category and a residue `i : ZMod n`, the *disk* `D_i(B)` is the
`n`-periodic complex with `B` in degrees `i` and `i + 1`, joined by the identity, and zero
elsewhere. We define it as the mapping cone of the identity of `B` placed in degree `i + 1`, so
that a single definition covers every period: for `n ≥ 2` the two copies of `B` sit in different
degrees, while for `n = 1` the disk is the differential module `B ⊞ B` with differential
`(a, b) ↦ (0, a)`. (Mathlib's two-term complex `HomologicalComplex.double (𝟙 B)` needs two
distinct degrees, so it does not cover `n = 1`.)

The disk is the free periodic complex on `B` in degree `i`: maps `D_i(B) ⟶ K` correspond to maps
`B ⟶ K.X i` (`TauCeti.PeriodicComplex.evalCompCoyonedaCorepresentableByDisk`). It is contractible.

The main result is that for `n ≥ 1` a periodic complex is contractible exactly when it is a
retract of a finite direct sum of disks. If `h` is a contraction of `K`, the sum of the maps
`D_i(K.X i) ⟶ K` corresponding to the identities of the terms of `K` is split in every degree,
and the null-homotopic map built from `h` and these degreewise sections is a section of it which
is a chain map. For the componentwise split exact structure, whose projective-injective objects
are the contractible complexes, this says that the projective-injective periodic complexes are
the retracts of finite direct sums of disks.

## Main definitions

* `TauCeti.PeriodicComplex.disk B i`: the disk `D_i(B)`, with its inclusions `disk.inl` of `B` in
  degree `i` and `disk.inr` of `B` in degree `i + 1`.
* `TauCeti.PeriodicComplex.disk.desc`: the map `D_i(B) ⟶ K` corresponding to `B ⟶ K.X i`.
* `TauCeti.PeriodicComplex.disk.homotopyToZero`: the contraction of a disk.
* `TauCeti.PeriodicComplex.diskCover K`: the map `⨁ᵢ D_i(K.X i) ⟶ K`.
* `TauCeti.PeriodicComplex.retractOfHomotopy`: a contractible periodic complex `K` is a retract
  of `⨁ᵢ D_i(K.X i)`.

## Main results

* `TauCeti.PeriodicComplex.nonempty_homotopy_id_zero_iff_exists_retract`: a periodic complex is
  contractible if and only if it is a retract of a finite direct sum of disks.
* `TauCeti.PeriodicComplex.split_isProjective_iff_exists_retract`,
  `TauCeti.PeriodicComplex.split_isInjective_iff_exists_retract`: the projective-injective
  objects of the componentwise split exact structure on periodic complexes are the retracts of
  finite direct sums of disks.

## References

* B. Keller, *Chain complexes and stable categories*, Manuscripta Mathematica **67** (1990),
  379–417, Section 1.
* T. Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters **25**
  (2018), 199–236, Section 3.
-/

public section

universe v u

namespace TauCeti.PeriodicComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {n : ℕ}

/-- `B` placed in degree `i + 1`, whose identity has the disk `D_i(B)` as mapping cone. -/
private noncomputable abbrev diskTop (B : C) (i : ZMod n) : CochainComplex C (ZMod n) :=
  (single C (ComplexShape.up (ZMod n)) (i + 1)).obj B

/-- The disk `D_i(B)`: the periodic complex with `B` in degrees `i` and `i + 1`, joined by the
identity. It is the mapping cone of the identity of `B` placed in degree `i + 1`; for `n = 1` the
two copies of `B` are the two summands of the single term `B ⊞ B`, with differential
`(a, b) ↦ (0, a)`. -/
-- Composites with Mathlib's cone components must typecheck at the instance transparency.
@[implicit_reducible]
noncomputable def disk (B : C) (i : ZMod n) : CochainComplex C (ZMod n) :=
  homotopyCofiber (𝟙 (diskTop B i))

namespace disk

variable (B : C) (i : ZMod n)

/-- The inclusion of `B` into the disk `D_i(B)` in degree `i`. -/
noncomputable def inl : B ⟶ (disk B i).X i :=
  (singleObjXSelf _ (i + 1) B).inv ≫ homotopyCofiber.inlX (𝟙 (diskTop B i)) (i + 1) i (by simp)

/-- The inclusion of `B` into the disk `D_i(B)` in degree `i + 1`. -/
noncomputable def inr : B ⟶ (disk B i).X (i + 1) :=
  (singleObjXSelf _ (i + 1) B).inv ≫ homotopyCofiber.inrX (𝟙 (diskTop B i)) (i + 1)

/-- The differential of the disk sends the copy of `B` in degree `i` identically onto the copy of
`B` in degree `i + 1`. -/
@[reassoc (attr := simp)]
theorem inl_d : inl B i ≫ (disk B i).d i (i + 1) = inr B i := by
  simp [disk, inl, inr,
    homotopyCofiber.inlX_d (𝟙 (diskTop B i)) i (i + 1) (i + 1 + 1) (by simp) (by simp)]

/-- The differential of the disk vanishes on the copy of `B` in degree `i + 1`. -/
@[reassoc (attr := simp)]
theorem inr_d (k : ZMod n) : inr B i ≫ (disk B i).d (i + 1) k = 0 := by
  simp only [disk, inr, homotopyCofiber_d, Category.assoc, homotopyCofiber.inrX_d,
    single_obj_d, zero_comp, comp_zero]

/-- The disk `D_i(B)` vanishes outside the degrees `i` and `i + 1`. -/
theorem isZero_X (k : ZMod n) (h₀ : k ≠ i) (h₁ : k ≠ i + 1) : IsZero ((disk B i).X k) :=
  homotopyCofiber.isZero_X (𝟙 (diskTop B i)) k (isZero_single_obj_X _ _ _ _ h₁) fun j hj =>
    isZero_single_obj_X _ _ _ _ fun hj' => h₀ (by
      simp only [ComplexShape.up_Rel] at hj
      exact add_right_cancel (hj.trans hj'))

/-- **The disk is contractible.** -/
noncomputable def homotopyToZero : Homotopy (𝟙 (disk B i)) 0 :=
  homotopyCofiber.homotopyToZeroOfId _ fun j => ⟨j - 1, by simp⟩

variable {B i} {K : CochainComplex C (ZMod n)}

/-- The chain map from `B` placed in degree `i + 1` to `K` with component `f ≫ d`. -/
private noncomputable def descSingle (f : B ⟶ K.X i) : diskTop B i ⟶ K :=
  mkHomFromSingle (f ≫ K.d i (i + 1)) fun _ _ => by simp

/-- The null-homotopy of `descSingle f` given by `f`. -/
private noncomputable def descHomotopy (f : B ⟶ K.X i) :
    Homotopy (𝟙 _ ≫ descSingle f) 0 where
  hom k l :=
    if hk : k = i + 1 then
      if hl : l = i then
        (singleObjXIsoOfEq (ComplexShape.up (ZMod n)) (i + 1) B k hk).hom ≫ f ≫
          (K.XIsoOfEq hl).inv
      else 0
    else 0
  zero k l hlk := by
    split_ifs with hk hl
    · exact absurd (by simp [hk, hl]) hlk
    all_goals rfl
  comm k := by
    by_cases hk : k = i + 1
    · subst hk
      rw [dNext_eq _ (show (ComplexShape.up (ZMod n)).Rel (i + 1) (i + 1 + 1) by simp),
        prevD_eq _ (show (ComplexShape.up (ZMod n)).Rel i (i + 1) by simp)]
      simp [descSingle, singleObjXSelf]
    · exact (isZero_single_obj_X _ _ _ _ hk).eq_of_src _ _

omit [HasBinaryBiproducts C] in
private theorem descHomotopy_hom (f : B ⟶ K.X i) :
    (descHomotopy f).hom (i + 1) i = (singleObjXSelf _ (i + 1) B).hom ≫ f := by
  simp [descHomotopy, singleObjXSelf]

/-- The map `D_i(B) ⟶ K` corresponding to `f : B ⟶ K.X i`. -/
noncomputable def desc (f : B ⟶ K.X i) : disk B i ⟶ K :=
  homotopyCofiber.desc (𝟙 (diskTop B i)) (descSingle f) (descHomotopy f)

@[reassoc (attr := simp)]
theorem inl_desc_f (f : B ⟶ K.X i) : inl B i ≫ (desc f).f i = f := by
  rw [inl, desc, Category.assoc, homotopyCofiber.inlX_desc_f, descHomotopy_hom,
    Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem inr_desc_f (f : B ⟶ K.X i) : inr B i ≫ (desc f).f (i + 1) = f ≫ K.d i (i + 1) := by
  rw [inr, desc, Category.assoc, homotopyCofiber.inrX_desc_f, descSingle, mkHomFromSingle_f,
    Iso.inv_hom_id_assoc]

/-- A map out of the disk `D_i(B)` is determined by its restriction to `B` in degree `i`. -/
@[ext]
theorem hom_ext {φ ψ : disk B i ⟶ K} (h : inl B i ≫ φ.f i = inl B i ≫ ψ.f i) : φ = ψ := by
  have h' : inr B i ≫ φ.f (i + 1) = inr B i ≫ ψ.f (i + 1) := by
    rw [← inl_d_assoc, ← inl_d_assoc, ← φ.comm, ← ψ.comm, reassoc_of% h]
  ext k
  apply homotopyCofiber.ext_from_X (𝟙 (diskTop B i)) (k + 1) k (by simp)
  · by_cases hk : k = i
    · subst hk
      rw [inl, Category.assoc, Category.assoc] at h
      exact (cancel_epi _).1 h
    · exact (isZero_single_obj_X _ _ _ _ fun h'' => hk (add_right_cancel h'')).eq_of_src _ _
  · by_cases hk : k = i + 1
    · subst hk
      rw [inr, Category.assoc, Category.assoc] at h'
      exact (cancel_epi _).1 h'
    · exact (isZero_single_obj_X _ _ _ _ hk).eq_of_src _ _

/-- Composing `disk.desc f` with a chain map `g` corresponds to composing `f` with `g` in degree
`i`. -/
@[simp]
theorem desc_comp {L : CochainComplex C (ZMod n)} (f : B ⟶ K.X i) (g : K ⟶ L) :
    desc f ≫ g = desc (f ≫ g.f i) :=
  hom_ext (by simp)

end disk

/-- **The disk `D_i(B)` is the free periodic complex on `B` in degree `i`**: it corepresents the
functor `K ↦ (B ⟶ K.X i)`. -/
noncomputable def evalCompCoyonedaCorepresentableByDisk (B : C) (i : ZMod n) :
    (eval C (ComplexShape.up (ZMod n)) i ⋙ coyoneda.obj (op B)).CorepresentableBy
      (disk B i) where
  homEquiv {K} :=
    { toFun g := disk.inl B i ≫ g.f i
      invFun f := disk.desc f
      left_inv g := disk.hom_ext (by simp)
      right_inv f := by simp }
  homEquiv_comp _ _ := by simp

theorem evalCompCoyonedaCorepresentableByDisk_homEquiv_apply (B : C) (i : ZMod n)
    {K : CochainComplex C (ZMod n)} (g : disk B i ⟶ K) :
    (evalCompCoyonedaCorepresentableByDisk B i).homEquiv g = disk.inl B i ≫ g.f i := (rfl)

theorem evalCompCoyonedaCorepresentableByDisk_homEquiv_symm_apply (B : C) (i : ZMod n)
    {K : CochainComplex C (ZMod n)} (f : B ⟶ K.X i) :
    (evalCompCoyonedaCorepresentableByDisk B i).homEquiv.symm f = disk.desc f := (rfl)

/-- A disk is zero in the periodic homotopy category. -/
theorem isZero_quotient_obj_disk (B : C) (i : ZMod n) :
    IsZero ((HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).obj (disk B i)) :=
  (HomotopyCategory.isZero_quotient_obj_iff _).2 ⟨disk.homotopyToZero B i⟩

variable [HasFiniteBiproducts C]

/-- A retract of a finite direct sum of disks is contractible. -/
theorem nonempty_homotopy_id_zero_of_retract {K : CochainComplex C (ZMod n)} {J : Type*}
    [Finite J] (B : J → C) (i : J → ZMod n) (r : Retract K (⨁ fun j => disk (B j) (i j))) :
    Nonempty (Homotopy (𝟙 K) 0) :=
  (nonempty_homotopy_id_zero_biproduct _ fun j => ⟨disk.homotopyToZero (B j) (i j)⟩).map
    (Homotopy.ofRetract r)

variable [NeZero n]

/-- The map `⨁ᵢ D_i(K.X i) ⟶ K` whose restriction to `D_i(K.X i)` corresponds to the identity of
`K.X i`. -/
noncomputable def diskCover (K : CochainComplex C (ZMod n)) :
    (⨁ fun i : ZMod n => disk (K.X i) i) ⟶ K :=
  biproduct.desc fun i => disk.desc (𝟙 (K.X i))

/-- The restriction of `diskCover K` to the summand `D_i(K.X i)` corresponds to the identity of
`K.X i`. -/
@[reassoc (attr := simp)]
theorem ι_diskCover (K : CochainComplex C (ZMod n)) (i : ZMod n) :
    biproduct.ι (fun i : ZMod n => disk (K.X i) i) i ≫ diskCover K = disk.desc (𝟙 (K.X i)) :=
  biproduct.ι_desc _ _

/-- In each degree `i`, the inclusion of `K.X i` into the summand `D_i(K.X i)` is a section of
`diskCover K`, which is therefore split in every degree. -/
@[reassoc (attr := simp)]
theorem disk_inl_ι_f_diskCover_f (K : CochainComplex C (ZMod n)) (i : ZMod n) :
    disk.inl (K.X i) i ≫ (biproduct.ι (fun i : ZMod n => disk (K.X i) i) i).f i ≫
      (diskCover K).f i = 𝟙 _ := by
  rw [← comp_f, ι_diskCover, disk.inl_desc_f]

/-- **A contractible periodic complex `K` is a retract of `⨁ᵢ D_i(K.X i)`.** The retraction is
`diskCover K`; its section is the null-homotopic map built from the contraction `h` and the
degreewise sections of `diskCover K`. -/
noncomputable def retractOfHomotopy {K : CochainComplex C (ZMod n)} (h : Homotopy (𝟙 K) 0) :
    Retract K (⨁ fun i : ZMod n => disk (K.X i) i) where
  i := Homotopy.nullHomotopicMap fun k l =>
    h.hom k l ≫ disk.inl (K.X l) l ≫ (biproduct.ι (fun i : ZMod n => disk (K.X i) i) l).f l
  r := diskCover K
  retract := by
    rw [Homotopy.nullHomotopicMap_comp]
    simp only [Category.assoc, disk_inl_ι_f_diskCover_f, Category.comp_id]
    rw [← h.sub_eq_nullHomotopicMap, sub_zero]

theorem retractOfHomotopy_i {K : CochainComplex C (ZMod n)} (h : Homotopy (𝟙 K) 0) :
    (retractOfHomotopy h).i = Homotopy.nullHomotopicMap fun k l =>
      h.hom k l ≫ disk.inl (K.X l) l ≫ (biproduct.ι (fun i : ZMod n => disk (K.X i) i) l).f l :=
  (rfl)

@[simp]
theorem retractOfHomotopy_r {K : CochainComplex C (ZMod n)} (h : Homotopy (𝟙 K) 0) :
    (retractOfHomotopy h).r = diskCover K := (rfl)

/-- **A periodic complex is contractible if and only if it is a retract of a finite direct sum of
disks.** -/
theorem nonempty_homotopy_id_zero_iff_exists_retract (K : CochainComplex C (ZMod n)) :
    Nonempty (Homotopy (𝟙 K) 0) ↔
      ∃ (J : Type) (_ : Finite J) (B : J → C) (i : J → ZMod n),
        Nonempty (Retract K (⨁ fun j => disk (B j) (i j))) :=
  ⟨fun ⟨h⟩ => ⟨ZMod n, inferInstance, K.X, id, ⟨retractOfHomotopy h⟩⟩,
    fun ⟨_, _, B, i, ⟨r⟩⟩ => nonempty_homotopy_id_zero_of_retract B i r⟩

/-- **The projective periodic complexes are the retracts of finite direct sums of disks**, for the
componentwise split exact structure. -/
theorem split_isProjective_iff_exists_retract (K : CochainComplex C (ZMod n)) :
    ((ExactStructure.split C).homologicalComplex (ComplexShape.up (ZMod n))).isProjective K ↔
      ∃ (J : Type) (_ : Finite J) (B : J → C) (i : J → ZMod n),
        Nonempty (Retract K (⨁ fun j => disk (B j) (i j))) := by
  rw [ExactStructure.homologicalComplex_split_isProjective_iff (fun i => ⟨i + 1, by simp⟩),
    nonempty_homotopy_id_zero_iff_exists_retract]

/-- **The injective periodic complexes are the retracts of finite direct sums of disks**, for the
componentwise split exact structure. -/
theorem split_isInjective_iff_exists_retract (K : CochainComplex C (ZMod n)) :
    ((ExactStructure.split C).homologicalComplex (ComplexShape.up (ZMod n))).isInjective K ↔
      ∃ (J : Type) (_ : Finite J) (B : J → C) (i : J → ZMod n),
        Nonempty (Retract K (⨁ fun j => disk (B j) (i j))) := by
  rw [ExactStructure.homologicalComplex_split_isInjective_iff (fun i => ⟨i - 1, by simp⟩),
    nonempty_homotopy_id_zero_iff_exists_retract]

end TauCeti.PeriodicComplex
