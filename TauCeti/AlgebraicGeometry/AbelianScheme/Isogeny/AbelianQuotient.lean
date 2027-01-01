/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Etale
public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.SubgroupQuotient
public import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.Homomorphism
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Represented
public import TauCeti.AlgebraicGeometry.Pullback.Over
public import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import TauCeti.CategoryTheory.Monoidal.Mon.Epi

/-!
# The quotient of an abelian scheme by a finite locally free subgroup scheme

Let `A` be an abelian scheme over a scheme `S` and `i : H ⟶ A` a finite locally free closed subgroup
scheme. This file defines the abelian scheme `A / H`
(`TauCeti.AlgebraicGeometry.AbelianScheme.AbelianQuotient`) with its quotient homomorphism
`AbelianQuotient.mk : A ⟶ A / H`, and proves the properties that characterize it. There is no
assumption on `S`, on the residue characteristics, or on the rank of `H`, which may vary on `S`. The
subgroup scheme may be nonreduced, such as the kernel of Frobenius.

* The quotient homomorphism is an isogeny whose kernel is `H` and whose degree is the rank of `H`
  (`AbelianQuotient.isIsogeny_mk`, `AbelianQuotient.isPullback_mk`, `AbelianQuotient.degree_mk`).
* Two points of `A` have the same image in `A / H` exactly when they differ by a point of `H`. So
  `A / H` is the coequalizer of the two maps `A × H ⇉ A` given by `(x, c) ↦ x` and
  `(x, c) ↦ x + i(c)`, among all schemes over `S` (`AbelianQuotient.isKernelPair_mk`,
  `AbelianQuotient.isColimitMk`). It also represents the quotient sheaf of these maps in the fppf
  topology (`AbelianQuotient.isIso_quotientSheafDesc_mk`).
* A homomorphism from `A` to any group scheme over `S` that kills `H` factors uniquely through
  `A / H`, by a homomorphism (`AbelianQuotient.desc`, `AbelianQuotient.hom_ext`). For a homomorphism
  of abelian schemes the factorization is one too (`AbelianQuotient.descHom`).
* The target of every surjective homomorphism of abelian schemes with kernel `H` is `A / H`
  (`AbelianQuotient.isoOfIsPullback`). In particular multiplication by `n ≠ 0` identifies `A / A[n]`
  with `A` (`AbelianQuotient.torsionIso`).
* The formation of `A / H` commutes with every base change `T ⟶ S`, compatibly with the quotient
  homomorphisms (`AbelianQuotient.baseChangeIso`) and the induced homomorphisms
  (`AbelianQuotient.map_descHom`).

The quotient is chosen from the existence theorem
`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isIsogeny_isKernelPair`.

## References

* D. Mumford, *Abelian Varieties*, §12: quotients of an abelian variety by finite subgroup
  schemes and their universal property.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §§1.7–1.9.
* [Stacks Project, Tag 03C5](https://stacks.math.columbia.edu/tag/03C5): quotient sheaves which are
  representable.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open _root_.AlgebraicGeometry
open scoped CategoryTheory.Obj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S) {H : Over S}

section

variable [GrpObj H] (i : H ⟶ A.toOver) [IsMonHom i] [Mono i] [IsFinite H.hom] [Flat H.hom]
  [LocallyOfFinitePresentation H.hom]

/-- The quotient `A / H` of an abelian scheme `A` over `S` by a finite locally free closed subgroup
scheme `i : H ⟶ A`. It is an abelian scheme over `S`, with quotient homomorphism
`AbelianQuotient.mk A i : A ⟶ A / H`. -/
noncomputable def AbelianQuotient : AbelianScheme S :=
  (A.exists_isIsogeny_isKernelPair i).choose

namespace AbelianQuotient

/-- The quotient homomorphism `A ⟶ A / H`. -/
noncomputable def mk : A ⟶ A.AbelianQuotient i :=
  (A.exists_isIsogeny_isKernelPair i).choose_spec.choose

/-- The quotient homomorphism `A ⟶ A / H` is an isogeny. -/
theorem isIsogeny_mk : IsIsogeny (mk A i) :=
  (A.exists_isIsogeny_isKernelPair i).choose_spec.choose_spec.1

/-- Two points of `A` have the same image in `A / H` exactly when they differ by a point of `H`: the
kernel pair of the quotient homomorphism is the translation relation along `i`, the pair of maps
`A × H ⇉ A` given by `(x, c) ↦ x` and `(x, c) ↦ x + i(c)`. As the quotient homomorphism is finite
locally free and surjective, this says that `A` is a torsor under `H` over `A / H`; see
`TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.isTorsor_kernel` for the torsor of an isogeny
under its kernel. -/
theorem isKernelPair_mk :
    IsKernelPair (toOverHom (mk A i)) (fst A.toOver H) (rightTranslationAlong i) :=
  (A.exists_isIsogeny_isKernelPair i).choose_spec.choose_spec.2

/-- The quotient homomorphism `A ⟶ A / H` is finite. -/
instance isFinite_mk_left : IsFinite (toOverHom (mk A i)).left :=
  (isIsogeny_mk A i).isFinite

/-- The quotient homomorphism `A ⟶ A / H` is flat. -/
instance flat_mk_left : Flat (toOverHom (mk A i)).left :=
  (isIsogeny_mk A i).flat

/-- The quotient homomorphism `A ⟶ A / H` is surjective. -/
instance surjective_mk_left : Surjective (toOverHom (mk A i)).left :=
  (isIsogeny_mk A i).surjective

/-- **The kernel of the quotient homomorphism is `H`**: the subgroup scheme `i : H ⟶ A` is the fibre
of `A ⟶ A / H` over the zero section. -/
theorem isPullback_mk :
    IsPullback i (toUnit H) (toOverHom (mk A i)) η[(A.AbelianQuotient i).toOver] := by
  simpa only [one_hom] using
    isPullback_one_of_isKernelPair_rightTranslationAlong i _ (isKernelPair_mk A i)

/-- The quotient homomorphism `A ⟶ A / H` kills `H`. -/
@[reassoc (attr := simp)]
theorem comp_mk : i ≫ toOverHom (mk A i) = 1 :=
  (isPullback_mk A i).w.trans Hom.one_def.symm

/-- **The rank of the quotient homomorphism** at a point of `A / H` is the rank of `H` at its image
in `S`. -/
@[simp]
theorem finrank_mk_left (b : (A.AbelianQuotient i).toScheme) :
    (toOverHom (mk A i)).left.finrank b = H.hom.finrank ((A.AbelianQuotient i).toOver.hom b) :=
  GroupScheme.finrank_left_eq_finrank_of_isKernelPair i _ (isKernelPair_mk A i) b

/-- **The degree of the quotient homomorphism is the rank of `H`**, as a function on `S`. -/
@[simp]
theorem degree_mk : GroupScheme.degree (toGrpFunctor.map (mk A i)) = H.hom.finrank :=
  (isIsogeny_mk A i).degree_eq_finrank_of_isKernelPair i (isKernelPair_mk A i)

/-- The quotient homomorphism `A ⟶ A / H` is an isomorphism exactly when `H` is the trivial group
scheme over `S`. -/
theorem isIso_mk_iff : IsIso (mk A i) ↔ IsIso H.hom := by
  rw [(isIsogeny_mk A i).isIso_iff_degree_eq_one, degree_mk, H.hom.isIso_iff_finrank_eq]

/-- The quotient homomorphism `A ⟶ A / H` is an epimorphism of abelian schemes. -/
instance epi_mk : Epi (mk A i) :=
  -- `toOverFunctor.map` is `toOverHom` by definition
  toOverFunctor.epi_of_epi_map (inferInstanceAs (Epi (toOverHom (mk A i))))

/-- **`A / H` is the quotient of `A` by translations**: it is the coequalizer, in schemes over `S`,
of the two maps `A × H ⇉ A` given by `(x, c) ↦ x` and `(x, c) ↦ x + i(c)`. -/
noncomputable def isColimitMk :
    IsColimit (Cofork.ofπ (toOverHom (mk A i)) (isKernelPair_mk A i).w) :=
  (isKernelPair_mk A i).toCoequalizer'

open TauCeti.CategoryTheory in
/-- **`A / H` represents the quotient sheaf**: in the fppf topology, the factorization of
`A ⟶ A / H` through the quotient sheaf of the two maps `A × H ⇉ A` given by `(x, c) ↦ x` and
`(x, c) ↦ x + i(c)` is an isomorphism. -/
instance isIso_quotientSheafDesc_mk : IsIso (quotientSheaf.desc.{0} (J := Scheme.fppfTopology)
    (s := (rightTranslationAlong i).left) (t := (fst A.toOver H).left)
    (Scheme.fppfTopology.uliftYoneda.{0}.map (toOverHom (mk A i)).left)
    (quotientSheaf.uliftYoneda_map_condition
      ((isKernelPair_mk A i).map (Over.forget S)).w)) :=
  Spaces.quotientSheaf.isIso_desc_of_isKernelPair (toOverHom (mk A i)).left
    ((isKernelPair_mk A i).map (Over.forget S))

/-! ### The universal property -/

section Desc

variable {A i}

/-- Two morphisms over `S` out of `A / H` are equal if they agree on `A`. -/
@[ext]
theorem hom_ext {Y : Over S} {g g' : (A.AbelianQuotient i).toOver ⟶ Y}
    (h : toOverHom (mk A i) ≫ g = toOverHom (mk A i) ≫ g') : g = g' :=
  (cancel_epi _).mp h

section GroupScheme

variable {C : Over S} [MonObj C] (f : A.toOver ⟶ C) [IsMonHom f] (hf : i ≫ f = 1)

/-- **The universal property of `A / H`.** A homomorphism `f` from `A` to a group scheme `C` over
`S`, or only a monoid scheme, that kills `H` induces a homomorphism `A / H ⟶ C`. It is the only
morphism over `S` whose composite with `A ⟶ A / H` is `f` (`AbelianQuotient.mk_desc`,
`AbelianQuotient.hom_ext`). -/
noncomputable def desc : (A.AbelianQuotient i).toOver ⟶ C :=
  Cofork.IsColimit.desc (isColimitMk A i) f (rightTranslationAlong_comp_of_comp_eq_one i f hf).symm

@[reassoc (attr := simp)]
theorem mk_desc : toOverHom (mk A i) ≫ desc f hf = f :=
  Cofork.IsColimit.π_desc' (isColimitMk A i) f _

/-- The morphism `A / H ⟶ C` induced by a homomorphism is a homomorphism. -/
instance isMonHom_desc : IsMonHom (desc f hf) :=
  have : IsMonHom (toOverHom (mk A i) ≫ desc f hf) := (mk_desc f hf).symm ▸ inferInstance
  isMonHom_of_epi_comp (toOverHom (mk A i)) _

variable (A i) in
@[simp]
theorem desc_mk : desc (toOverHom (mk A i)) (comp_mk A i) = 𝟙 _ := by
  ext
  simp

@[simp, reassoc]
theorem desc_comp {D : Over S} [MonObj D] (k : C ⟶ D) [IsMonHom k] :
    desc f hf ≫ k = desc (f ≫ k) (by rw [reassoc_of% hf, MonObj.one_comp]) := by
  ext
  simp

end GroupScheme

variable {C : AbelianScheme S} (f : A ⟶ C) (hf : i ≫ toOverHom f = 1)

/-- A homomorphism of abelian schemes `f : A ⟶ C` that kills `H` induces a homomorphism of abelian
schemes `A / H ⟶ C`. -/
noncomputable def descHom : A.AbelianQuotient i ⟶ C :=
  homMk (desc (toOverHom f) hf) (IsMonHom.one_hom _) (IsMonHom.mul_hom _)

@[simp]
theorem toOverHom_descHom : toOverHom (descHom f hf) = desc (toOverHom f) hf :=
  toOverHom_homMk _ _ _

@[simp, reassoc]
theorem mk_descHom : mk A i ≫ descHom f hf = f :=
  toOverHom_injective (by rw [toOverHom_comp, toOverHom_descHom, mk_desc])

variable (A i) in
@[simp]
theorem descHom_mk : descHom (mk A i) (comp_mk A i) = 𝟙 _ := by
  rw [← cancel_epi (mk A i), mk_descHom, Category.comp_id]

@[simp, reassoc]
theorem descHom_comp {D : AbelianScheme S} (k : C ⟶ D) :
    descHom f hf ≫ k =
      descHom (f ≫ k) (by rw [toOverHom_comp, reassoc_of% hf, MonObj.one_comp]) := by
  rw [← cancel_epi (mk A i), mk_descHom_assoc, mk_descHom]

end Desc

/-! ### Homomorphisms with kernel `H` -/

section Iso

variable {A i} {B : AbelianScheme S} (q : A ⟶ B) [Surjective (toOverHom q).left]
  (h : IsPullback i (toUnit H) (toOverHom q) η[B.toOver])

include h in
private theorem exists_iso : ∃ e : A.AbelianQuotient i ≅ B, mk A i ≫ e.hom = q :=
  have := (isIsogeny_of_isPullback q h).flat
  (existsUnique_iso_comp_eq_of_isKernelPair (mk A i) q i (isKernelPair_mk A i)
    (isKernelPair_rightTranslationAlong_of_isPullback_one _ _ h)).exists

/-- **The target of a surjective homomorphism with kernel `H` is `A / H`.** If `q : A ⟶ B` is a
surjective homomorphism of abelian schemes with scheme-theoretic kernel `i : H ⟶ A`, then it induces
an isomorphism `A / H ≅ B`. -/
noncomputable def isoOfIsPullback : A.AbelianQuotient i ≅ B :=
  (exists_iso q h).choose

@[reassoc (attr := simp)]
theorem mk_isoOfIsPullback_hom : mk A i ≫ (isoOfIsPullback q h).hom = q :=
  (exists_iso q h).choose_spec

@[reassoc (attr := simp)]
theorem comp_isoOfIsPullback_inv : q ≫ (isoOfIsPullback q h).inv = mk A i := by
  rw [Iso.comp_inv_eq, mk_isoOfIsPullback_hom]

/-- The isomorphism `A / H ≅ B` is the homomorphism that `q` induces on `A / H`. -/
theorem isoOfIsPullback_hom :
    (isoOfIsPullback q h).hom = descHom q (h.w.trans Hom.one_def.symm) := by
  rw [← cancel_epi (mk A i), mk_isoOfIsPullback_hom, mk_descHom]

@[simp]
theorem toOverHom_isoOfIsPullback_hom :
    toOverHom (isoOfIsPullback q h).hom = desc (toOverHom q) (h.w.trans Hom.one_def.symm) := by
  rw [isoOfIsPullback_hom, toOverHom_descHom]

end Iso

end AbelianQuotient

end

/-! ### Base change -/

section BaseChange

variable (i : H ⟶ A.toOver) {T : Scheme.{u}} (p : T ⟶ S)

/-- The base change `H_T ⟶ A_T` of a morphism `i : H ⟶ A` along `p : T ⟶ S`. It is
`(Over.pullback p).map i` (`AbelianScheme.baseChangeι_def`), with the base change `A_T` as an
abelian scheme in its type. -/
noncomputable def baseChangeι : (Over.pullback p).obj H ⟶ (A.baseChange p).toOver :=
  (Over.pullback p).map i

theorem baseChangeι_def : baseChangeι A i p = (Over.pullback p).map i :=
  (rfl)

instance mono_baseChangeι [Mono i] : Mono (baseChangeι A i p) :=
  -- `baseChangeι A i p` is `(Over.pullback p).map i`, with the same group laws, by definition
  inferInstanceAs (Mono ((Over.pullback p).map i))

variable {A i} in
/-- If a homomorphism `f : A ⟶ C` kills `H`, its base change `A_T ⟶ C_T` kills `H_T`. -/
theorem baseChangeι_comp_map_eq_one {C : AbelianScheme S} (f : A ⟶ C)
    (hf : i ≫ toOverHom f = 1) :
    baseChangeι A i p ≫
      toOverHom (A := A.baseChange p) (B := C.baseChange p) ((baseChangeFunctor p).map f) = 1 := by
  -- `toOverHom ((baseChangeFunctor p).map f)` is by definition the pullback of `toOverHom f`
  have h : (Over.pullback p).map i ≫ (Over.pullback p).map (toOverHom f) = 1 := by
    rw [← Functor.map_comp, hf, Functor.map_one]
  exact h

variable [GrpObj H] [IsMonHom i]

instance isMonHom_baseChangeι : IsMonHom (baseChangeι A i p) :=
  -- as in `mono_baseChangeι`
  inferInstanceAs (IsMonHom ((Over.pullback p).map i))

namespace AbelianQuotient

variable [Mono i] [IsFinite H.hom] [Flat H.hom] [LocallyOfFinitePresentation H.hom]

private theorem exists_baseChangeIso :
    ∃ e : (A.baseChange p).AbelianQuotient (baseChangeι A i p) ≅
        (A.AbelianQuotient i).baseChange p,
      mk (A.baseChange p) (baseChangeι A i p) ≫ e.hom = (baseChangeFunctor p).map (mk A i) :=
  -- `baseChangeι A i p` is `(Over.pullback p).map i` by definition
  (existsUnique_iso_baseChange_of_isKernelPair (mk A i) (isKernelPair_mk A i) p
    (mk (A.baseChange p) (baseChangeι A i p)) (isKernelPair_mk _ _)).exists

/-- **Quotients commute with base change**: for `p : T ⟶ S`, the base change `(A / H)_T` is the
quotient `A_T / H_T`. The isomorphism respects the quotient homomorphisms
(`AbelianQuotient.map_mk_baseChangeIso_hom`). -/
noncomputable def baseChangeIso : (A.AbelianQuotient i).baseChange p ≅
    (A.baseChange p).AbelianQuotient (baseChangeι A i p) :=
  (exists_baseChangeIso A i p).choose.symm

@[reassoc (attr := simp)]
theorem mk_baseChangeIso_inv :
    mk (A.baseChange p) (baseChangeι A i p) ≫ (baseChangeIso A i p).inv =
      (baseChangeFunctor p).map (mk A i) :=
  (exists_baseChangeIso A i p).choose_spec

@[simp]
theorem map_mk_baseChangeIso_hom :
    (baseChangeFunctor p).map (mk A i) ≫ (baseChangeIso A i p).hom =
      mk (A.baseChange p) (baseChangeι A i p) :=
  -- `(baseChangeFunctor p).obj B` is `B.baseChange p` by definition
  (Iso.eq_comp_inv _).mp (mk_baseChangeIso_inv A i p).symm

-- This is not generated by `reassoc`, which would leave the three morphisms associated to the left:
-- the middle object `(A / H)_T` appears in two forms that agree only by definition.
@[simp]
theorem map_mk_baseChangeIso_hom_assoc {D : AbelianScheme T}
    (k : (A.baseChange p).AbelianQuotient (baseChangeι A i p) ⟶ D) :
    (baseChangeFunctor p).map (mk A i) ≫ (baseChangeIso A i p).hom ≫ k =
      mk (A.baseChange p) (baseChangeι A i p) ≫ k :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) (map_mk_baseChangeIso_hom A i p))

variable {A i} {C : AbelianScheme S} (f : A ⟶ C)

/-- **Induced homomorphisms commute with base change**: under `(A / H)_T ≅ A_T / H_T`, the base
change of the homomorphism `A / H ⟶ C` induced by `f` is induced by the base change of `f`. -/
theorem map_descHom (hf : i ≫ toOverHom f = 1) :
    (baseChangeFunctor p).map (descHom f hf) =
      (baseChangeIso A i p).hom ≫ descHom (C := C.baseChange p) (i := baseChangeι A i p)
        ((baseChangeFunctor p).map f) (baseChangeι_comp_map_eq_one p f hf) := by
  -- `(baseChangeFunctor p).obj B` is `B.baseChange p` by definition
  refine (Iso.inv_comp_eq _).mp ((cancel_epi (mk (A.baseChange p) (baseChangeι A i p))).mp ?_)
  refine ((mk_baseChangeIso_inv_assoc A i p _).trans ?_).trans (mk_descHom _ _).symm
  exact ((baseChangeFunctor p).map_comp _ _).symm.trans (congrArg _ (mk_descHom f hf))

end AbelianQuotient

end BaseChange

namespace AbelianQuotient

/-! ### The quotient by the `n`-torsion -/

section Torsion

variable (n : ℤ) [NeZero n]

private theorem exists_torsionIso :
    ∃ e : A.AbelianQuotient (GroupScheme.torsionι (CommGrp.mk A.toOver) n) ≅ A,
      toOverHom (mk A (GroupScheme.torsionι (CommGrp.mk A.toOver) n) ≫ e.hom) = A.mulBy n := by
  let m : A ⟶ A := (homEquivIsMonHom A A).symm ⟨A.mulBy n, inferInstance⟩
  have hm : toOverHom m = A.mulBy n := toOverHom_homEquivIsMonHom_symm_apply _
  have : Surjective (toOverHom m).left := hm ▸ surjective_mulBy_left (.inl (NeZero.ne n))
  refine ⟨isoOfIsPullback m ?_, by rw [mk_isoOfIsPullback_hom, hm]⟩
  rw [hm, mulBy_eq_zpow]
  exact GroupScheme.isPullback_torsionι (CommGrp.mk A.toOver) n

/-- **The quotient of `A` by its `n`-torsion is `A`**, for `n ≠ 0` in every residue characteristic.
The quotient homomorphism corresponds to multiplication by `n`. -/
noncomputable def torsionIso :
    A.AbelianQuotient (GroupScheme.torsionι (CommGrp.mk A.toOver) n) ≅ A :=
  (exists_torsionIso A n).choose

@[reassoc (attr := simp)]
theorem toOverHom_mk_torsionIso_hom :
    toOverHom (mk A (GroupScheme.torsionι (CommGrp.mk A.toOver) n)) ≫
      toOverHom (torsionIso A n).hom = A.mulBy n :=
  (toOverHom_comp _ _).symm.trans (exists_torsionIso A n).choose_spec

@[reassoc (attr := simp)]
theorem mulBy_comp_toOverHom_torsionIso_inv :
    A.mulBy n ≫ toOverHom (torsionIso A n).inv =
      toOverHom (mk A (GroupScheme.torsionι (CommGrp.mk A.toOver) n)) := by
  rw [← toOverHom_mk_torsionIso_hom, ← toOverHom_comp, ← toOverHom_comp]
  simp

end Torsion

end AbelianQuotient

end TauCeti.AlgebraicGeometry.AbelianScheme
