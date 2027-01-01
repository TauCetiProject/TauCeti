/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.Finiteness
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.FiniteType
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.GroupTheory.Index.Map
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Finite morphisms of group algebras

For a homomorphism `p : M →* N` of commutative groups, `R[N]` is finite over `R[M]`
through `mapDomainRingHom R p` if the cokernel of `p` is finite. Over a nonzero coefficient
ring the converse holds as well. No injectivity or finite generation of the groups is needed.

Coset representatives span the target as a module over the source. Conversely, the group
algebra of the cokernel is a quotient of the target on which the source acts through its
augmentation, so finiteness forces its standard basis to be finite.

This is the coordinate-ring finiteness criterion for morphisms of diagonalizable groups;
it supplies the finiteness condition in the character description of their isogenies.

Without commutativity, `R[N]` is still a finitely generated `R[M]`-module through any monoid
homomorphism `p : M →* N` into a finite monoid, since it is already finitely generated over `R`
(`TauCeti.MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite`). This is the finiteness behind
restricting representations of a finite group along a homomorphism. For any homomorphism
`p : M →* N` of commutative monoids whose target is covered by translates of the image of `p` along
a family `s : ι → N`, the monomials `single (s i) 1` span `R[N]` as an `R[M]`-module
(`TauCeti.MonoidAlgebra.span_range_single_eq_top_of_forall_exists_mul`). When the translate family
is finite, `R[N]` is a finite `R[M]`-module over any commutative semiring `R`
(`TauCeti.MonoidAlgebra.mapDomainRingHom_moduleFinite_of_exists_finset_mul`), and hence
`(mapDomainRingHom R p).Finite` holds over any commutative ring `R`
(`TauCeti.MonoidAlgebra.mapDomainRingHom_finite_of_exists_finset_mul`). Combining this with
bounded-shift representatives for submonoid saturations shows that `R[N]` is finite over `R[M]`
whenever `N` is finitely generated and every element of `N` has a positive power in the image of
`p` (`TauCeti.MonoidAlgebra.mapDomainRingHom_moduleFinite_of_forall_mem_powSaturation` and
`TauCeti.MonoidAlgebra.mapDomainRingHom_finite_of_forall_mem_powSaturation`), and that `R[T]` is
finite over `R[S]` for any finitely generated `T` with `S ≤ T ≤ S.powSaturation`
(`Submonoid.FG.moduleFinite_mapDomainRingHom_inclusion_of_le_powSaturation` and
`Submonoid.FG.finite_mapDomainRingHom_inclusion_of_le_powSaturation`), and hence that for a
finitely generated submonoid `S` the algebra of its saturation in an ambient free abelian group or
in `AddSubgroup.closure (S : Set G)` (for any abelian group `G`) is finite over `R[S]`
(`AddSubmonoid.FG.finite_mapDomainRingHom_inclusion_nsmulSaturation` and
`AddSubmonoid.FG.finite_mapDomainRingHom_inclusion_nsmulSaturation_inf_closure`).

If the group algebra of a commutative group over a nonzero ring is a quotient of an algebra of
finite type, then the group is finitely generated
(`TauCeti.MonoidAlgebra.finite_additive_of_surjective`).

Over a nonzero ring, for abelian groups of the same rank, with `M` free of finite rank, a
homomorphism `p` for which `R[N]` is finite over `R[M]` is injective
(`TauCeti.MonoidAlgebra.injective_of_mapDomainRingHom_finite`). So a finite homomorphism of split
tori of the same rank is an isogeny.
-/

public section

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

/-- If every element of `N` is a translate `s i * p m` of an element of `p`'s image by a member of
a family `s : ι → N`, then the monomials `single (s i) 1` span `R[N]` as an `R[M]`-module along
`mapDomainRingHom R p` over any commutative semiring `R`. -/
@[to_additive (dont_translate := R)
  TauCeti.AddMonoidAlgebra.span_range_single_eq_top_of_forall_exists_add
  /-- If every element of `N` is a shift `s i + p m` of an element of `p`'s image by a member of a
  family `s : ι → N`, then the monomials `single (s i) 1` span `R[N]` as an `R[M]`-module along
  `mapDomainRingHom R p` over any commutative semiring `R`. -/]
theorem span_range_single_eq_top_of_forall_exists_mul {ι M N : Type*} [CommMonoid M]
    [CommMonoid N] (R : Type*) [CommSemiring R] (p : M →* N) (s : ι → N)
    (hs : ∀ n : N, ∃ i : ι, ∃ m : M, n = s i * p m) :
    letI := (mapDomainRingHom R p).toAlgebra
    Submodule.span (MonoidAlgebra R M) (Set.range fun i ↦ single (s i) (1 : R)) =
      (⊤ : Submodule (MonoidAlgebra R M) (MonoidAlgebra R N)) := by
  let := (mapDomainRingHom R p).toAlgebra
  rw [eq_top_iff]
  rintro x -
  induction x using induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | single n r =>
    obtain ⟨i, m, hnm⟩ := hs n
    have hprod : p m * s i = n := by rw [mul_comm, hnm]
    have hmem := Submodule.smul_mem
      (Submodule.span (MonoidAlgebra R M) (Set.range fun i ↦ single (s i) (1 : R)))
      (single m r) (Submodule.subset_span ⟨i, rfl⟩)
    simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mapDomainRingHom_apply,
      mapDomain_single, single_mul_single, mul_one, hprod] using hmem

section CommGroup

variable (R : Type*) {M N : Type*} [CommGroup M] [CommGroup N]

/-- Monomials indexed by representatives of the cokernel span the target group
algebra as a module over the source group algebra. -/
theorem span_range_single_quotient_eq_top [CommSemiring R] (p : M →* N)
    (s : N ⧸ p.range → N) (hs : Function.RightInverse s (QuotientGroup.mk' p.range)) :
    let := (mapDomainRingHom R p).toAlgebra
    Submodule.span (MonoidAlgebra R M) (Set.range fun q ↦ single (s q) (1 : R)) =
      (⊤ : Submodule (MonoidAlgebra R M) (MonoidAlgebra R N)) := by
  refine span_range_single_eq_top_of_forall_exists_mul R p s fun n ↦ ?_
  obtain ⟨m, hm⟩ : n / s (QuotientGroup.mk' p.range n) ∈ p.range :=
    QuotientGroup.eq_iff_div_mem.mp (hs (QuotientGroup.mk' p.range n)).symm
  exact ⟨QuotientGroup.mk' p.range n, m, by rw [hm, mul_comm, div_mul_cancel]⟩

variable [CommRing R]

/-- A homomorphism of commutative groups with finite cokernel induces a finite morphism of
group algebras, over any commutative coefficient ring. -/
theorem mapDomainRingHom_finite_of_finite_quotient (p : M →* N) [Finite (N ⧸ p.range)] :
    (mapDomainRingHom R p).Finite := by
  classical
  let := (mapDomainRingHom R p).toAlgebra
  apply Module.Finite.of_fg_top
  rw [← span_range_single_quotient_eq_top R p Quotient.out
    (fun q ↦ Quotient.out_eq' q)]
  exact Submodule.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩

/-- Over a nonzero commutative ring, the group-algebra map induced by a homomorphism of
commutative groups is finite exactly when its cokernel is finite. -/
@[simp]
theorem mapDomainRingHom_finite_iff_finite_quotient [Nontrivial R] (p : M →* N) :
    (mapDomainRingHom R p).Finite ↔ Finite (N ⧸ p.range) := by
  constructor
  · intro hp
    let q := QuotientGroup.mk' p.range
    have hq : (mapDomainRingHom R q).Finite :=
      RingHom.Finite.of_surjective _ (mapDomain_surjective (QuotientGroup.mk'_surjective _))
    have hcomp : (mapDomainRingHom R q).comp (mapDomainRingHom R p) =
        (algebraMap R (MonoidAlgebra R (N ⧸ p.range))).comp (augmentation R M) := by
      have hqp (m : M) : (p m : N ⧸ p.range) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
      apply ringHom_ext <;> intro <;> simp [q, hqp]
    have hfinite := hq.comp hp
    rw [hcomp] at hfinite
    have : Module.Finite R (MonoidAlgebra R (N ⧸ p.range)) :=
      RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite hfinite)
    exact Module.Finite.finite_basis (_root_.MonoidAlgebra.basis (N ⧸ p.range) R)
  · intro h
    exact mapDomainRingHom_finite_of_finite_quotient R p

end CommGroup

/-- **Finiteness over the algebra of any monoid mapping to a finite one.** For a monoid
homomorphism `p : M →* N` with `N` finite, `R[N]` is a finitely generated `R[M]`-module through
`mapDomainRingHom R p`, because it is already finitely generated over `R`. Neither monoid need be
commutative, so the algebras need not be, and the statement uses the module structure
`RingHom.toModule` rather than `RingHom.Finite`. -/
theorem mapDomainRingHom_moduleFinite_of_finite {R : Type*} [Semiring R] {M N : Type*}
    [Monoid M] [Monoid N] [Finite N] (p : M →* N) :
    letI := (mapDomainRingHom R p).toModule
    Module.Finite (MonoidAlgebra R M) (MonoidAlgebra R N) := by
  let := (mapDomainRingHom R p).toModule
  have := p.isScalarTower_mapDomain (R := R)
  exact Module.Finite.of_restrictScalars_finite R (MonoidAlgebra R M) (MonoidAlgebra R N)

/-- Let `p : X' → X` be a homomorphism of abelian groups of the same rank, where `X'` is free of
finite rank. If `R[X]` is finite over `R[X']` through `p`, for a nonzero commutative ring `R`, then
`p` is injective. -/
theorem injective_of_mapDomainRingHom_finite (R : Type*) [CommRing R] [Nontrivial R]
    {X X' : Type*} [AddCommGroup X] [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
    (hrank : Module.finrank ℤ X' = Module.finrank ℤ X) {p : Multiplicative X' →* Multiplicative X}
    (hp : (mapDomainRingHom R p).Finite) : Function.Injective p := by
  have hfin := (mapDomainRingHom_finite_iff_finite_quotient R p).mp hp
  -- Write `p` as a `ℤ`-linear map between the additive groups.
  obtain ⟨p, rfl⟩ := AddMonoidHom.toMultiplicative.surjective p
  obtain ⟨p, rfl⟩ : ∃ q : X' →ₗ[ℤ] X, q.toAddMonoidHom = p :=
    ⟨p.toIntLinearMap, AddMonoidHom.ext fun x ↦ congrFun p.coe_toIntLinearMap x⟩
  refine (AddMonoidHom.toMultiplicative_injective_iff _).mpr ?_
  rw [LinearMap.toAddMonoidHom_coe]
  exact LinearMap.injective_of_finiteIndex_range
    (LinearMap.range_toAddSubgroup p ▸
      AddMonoidHom.finite_quotient_range_toMultiplicative_iff.mp hfin) hrank

/-- If the group algebra `k[X]` of a commutative group `X` over a nontrivial ring `k` is a quotient
of a `k`-algebra of finite type, then `X` is finitely generated. So over a nontrivial base the
character group of a closed diagonalizable subgroup of an affine group of finite type is finitely
generated. -/
theorem finite_additive_of_surjective {k A X : Type*} [CommRing k] [Nontrivial k] [Ring A]
    [Algebra k A] [Algebra.FiniteType k A] [CommGroup X] {f : A →ₐ[k] MonoidAlgebra k X}
    (hf : Function.Surjective f) : Module.Finite ℤ (Additive X) :=
  have : Algebra.FiniteType k (MonoidAlgebra k X) := .of_surjective f hf
  Module.Finite.iff_addGroup_fg.2 (isAddFG_additive_iff.2 (finiteType_iff_fg.1 this))

end TauCeti.MonoidAlgebra

namespace RingHom

/-- **Finiteness along a coefficient map.** For a ring homomorphism `f : R →+* S` between
semirings and any monoid `G`, if `S` is finitely generated as an `R`-module through `f`,
then `S[G]` is finitely generated as an `R[G]`-module through the coefficient-extension map
`MonoidAlgebra.mapRingHom G f`: a finite `R`-spanning set of `S`, placed at the identity of
`G`, spans `S[G]` over `R[G]`. This is the finiteness input for restriction of scalars on
`G₀` along a coefficient extension. -/
theorem moduleFinite_mapRingHom_monoidAlgebra {R S G : Type*} [Semiring R] [Semiring S]
    [Monoid G] (f : R →+* S) (hf : letI := f.toModule; Module.Finite R S) :
    letI := (MonoidAlgebra.mapRingHom G f).toModule
    Module.Finite (MonoidAlgebra R G) (MonoidAlgebra S G) := by
  let := (MonoidAlgebra.mapRingHom G f).toModule
  let := f.toModule
  obtain ⟨t, htfin, ht⟩ := Submodule.fg_def.mp (Module.finite_def.mp hf)
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr
    ⟨MonoidAlgebra.single 1 '' t, htfin.image _, ?_⟩)
  rw [Submodule.eq_top_iff']
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single g b =>
    have hb : b ∈ Submodule.span R t := by rw [ht]; exact Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      have hstep : MonoidAlgebra.single g b
          = (MonoidAlgebra.single g (1 : R)) • (MonoidAlgebra.single 1 b) := by
        simp [RingHom.toModule_smul, MonoidAlgebra.mapRingHom_single,
          MonoidAlgebra.single_mul_single]
      rw [hstep]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_image_of_mem _ hb))
    | zero => simp
    | add x y _ _ hx hy =>
      have hstep : MonoidAlgebra.single g (x + y)
          = MonoidAlgebra.single g x + MonoidAlgebra.single g y :=
        MonoidAlgebra.single_add g x y
      rw [hstep]
      exact Submodule.add_mem _ hx hy
    | smul r b _ hb =>
      have hstep : MonoidAlgebra.single g (r • b)
          = ((MonoidAlgebra.single (1 : G) r : MonoidAlgebra R G)) •
            (MonoidAlgebra.single g b) := by
        rw [RingHom.toModule_smul]
        simp [RingHom.toModule_smul, MonoidAlgebra.mapRingHom_single,
          MonoidAlgebra.single_mul_single]
      rw [hstep]
      exact Submodule.smul_mem _ _ hb

end RingHom

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

/-- If the target of a commutative-monoid homomorphism `p : M →* N` is covered by finitely many
translates of the image of `p`, then `R[N]` is a finite `R[M]`-module along `mapDomainRingHom R p`
over any commutative semiring `R`. -/
@[to_additive (dont_translate := R)
  TauCeti.AddMonoidAlgebra.mapDomainRingHom_moduleFinite_of_exists_finset_add
  /-- If the target of a commutative additive-monoid homomorphism `p : M →+ N` is covered by
  finitely many shifts of the image of `p`, then `R[N]` is a finite `R[M]`-module along
  `mapDomainRingHom R p` over any commutative semiring `R`. -/]
theorem mapDomainRingHom_moduleFinite_of_exists_finset_mul {M N : Type*} [CommMonoid M]
    [CommMonoid N] (p : M →* N) (hF : ∃ F : Finset N, ∀ x : N, ∃ z ∈ F, ∃ s : M, x = z * p s)
    (R : Type*) [CommSemiring R] :
    letI := (mapDomainRingHom R p).toAlgebra
    Module.Finite (MonoidAlgebra R M) (MonoidAlgebra R N) := by
  obtain ⟨F, hF_mul⟩ := hF
  let := (mapDomainRingHom R p).toAlgebra
  apply Module.Finite.of_fg_top
  refine Submodule.fg_def.mpr ⟨Set.range fun z : F => single z.val (1 : R), Set.finite_range _, ?_⟩
  exact span_range_single_eq_top_of_forall_exists_mul R p Subtype.val fun x =>
    let ⟨z, hz, s, hx⟩ := hF_mul x
    ⟨⟨z, hz⟩, s, hx⟩

/-- If the target of a commutative-monoid homomorphism `p : M →* N` is covered by finitely many
translates of the image of `p`, then `mapDomainRingHom R p` is a finite ring homomorphism over any
commutative ring `R` (`RingHom.Finite` requires commutative rings; see
`TauCeti.MonoidAlgebra.mapDomainRingHom_moduleFinite_of_exists_finset_mul` for commutative
semirings). -/
@[to_additive (dont_translate := R)
  TauCeti.AddMonoidAlgebra.mapDomainRingHom_finite_of_exists_finset_add
  /-- If the target of a commutative additive-monoid homomorphism `p : M →+ N` is covered by
  finitely many shifts of the image of `p`, then `mapDomainRingHom R p` is a finite ring
  homomorphism over any commutative ring `R` (`RingHom.Finite` requires commutative rings; see
  `TauCeti.AddMonoidAlgebra.mapDomainRingHom_moduleFinite_of_exists_finset_add` for commutative
  semirings). -/]
theorem mapDomainRingHom_finite_of_exists_finset_mul {M N : Type*} [CommMonoid M] [CommMonoid N]
    (p : M →* N) (hF : ∃ F : Finset N, ∀ x : N, ∃ z ∈ F, ∃ s : M, x = z * p s)
    (R : Type*) [CommRing R] :
    (mapDomainRingHom R p).Finite :=
  mapDomainRingHom_moduleFinite_of_exists_finset_mul p hF R

/-- If every element of a finitely generated commutative monoid `N` has a positive power in the
image of `p : M →* N`, then `R[N]` is a finite `R[M]`-module along `mapDomainRingHom R p` over any
commutative semiring `R`. -/
@[to_additive (dont_translate := R)
  TauCeti.AddMonoidAlgebra.mapDomainRingHom_moduleFinite_of_forall_mem_nsmulSaturation
  /-- If every element of a finitely generated commutative additive monoid `N` has a positive
  multiple in the image of `p : M →+ N`, then `R[N]` is a finite `R[M]`-module along
  `mapDomainRingHom R p` over any commutative semiring `R`. -/]
theorem mapDomainRingHom_moduleFinite_of_forall_mem_powSaturation {M N : Type*} [CommMonoid M]
    [CommMonoid N] [Monoid.FG N] (p : M →* N)
    (hp : ∀ x : N, x ∈ (MonoidHom.mrange p).powSaturation) (R : Type*) [CommSemiring R] :
    letI := (mapDomainRingHom R p).toAlgebra
    Module.Finite (MonoidAlgebra R M) (MonoidAlgebra R N) := by
  obtain ⟨F, -, hF⟩ :=
    (Monoid.FG.fg_top (M := N)).exists_finset_subset_forall_exists_mul fun x _ ↦ hp x
  refine mapDomainRingHom_moduleFinite_of_exists_finset_mul p ⟨F, fun x ↦ ?_⟩ R
  obtain ⟨z, hz, _, ⟨s, rfl⟩, hx⟩ := hF x (Submonoid.mem_top x)
  exact ⟨z, hz, s, hx⟩

/-- If every element of a finitely generated commutative monoid `N` has a positive power in the
image of `p : M →* N`, then `mapDomainRingHom R p` is a finite ring homomorphism over any
commutative ring `R`. -/
@[to_additive (dont_translate := R)
  TauCeti.AddMonoidAlgebra.mapDomainRingHom_finite_of_forall_mem_nsmulSaturation
  /-- If every element of a finitely generated commutative additive monoid `N` has a positive
  multiple in the image of `p : M →+ N`, then `mapDomainRingHom R p` is a finite ring homomorphism
  over any commutative ring `R`. -/]
theorem mapDomainRingHom_finite_of_forall_mem_powSaturation {M N : Type*} [CommMonoid M]
    [CommMonoid N] [Monoid.FG N] (p : M →* N)
    (hp : ∀ x : N, x ∈ (MonoidHom.mrange p).powSaturation) (R : Type*) [CommRing R] :
    (mapDomainRingHom R p).Finite :=
  mapDomainRingHom_moduleFinite_of_forall_mem_powSaturation p hp R

end TauCeti.MonoidAlgebra

namespace Submonoid.FG

/-- If `S ≤ T ≤ S.powSaturation` in a commutative monoid `M` and `T` is finitely generated, then
`R[T]` is a finite `R[S]`-module along `MonoidAlgebra.mapDomainRingHom R (Submonoid.inclusion hST)`
over any commutative semiring `R`. -/
@[to_additive (dont_translate := R)
  /-- If `S ≤ T ≤ S.nsmulSaturation` in a commutative additive monoid `M` and `T` is finitely
  generated, then `R[T]` is a finite `R[S]`-module along
  `AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hST)` over any commutative semiring
  `R`. -/]
theorem moduleFinite_mapDomainRingHom_inclusion_of_le_powSaturation {M : Type*} [CommMonoid M]
    {S T : Submonoid M} (hT : T.FG) (R : Type*) [CommSemiring R] (hST : S ≤ T)
    (hTS : T ≤ S.powSaturation) :
    letI := (MonoidAlgebra.mapDomainRingHom R (Submonoid.inclusion hST)).toAlgebra
    Module.Finite (MonoidAlgebra R S) (MonoidAlgebra R T) :=
  TauCeti.MonoidAlgebra.mapDomainRingHom_moduleFinite_of_exists_finset_mul _
    (Submonoid.exists_finset_inclusion_mul hST (hT.exists_finset_subset_forall_exists_mul hTS)) R

/-- If `S ≤ T ≤ S.powSaturation` in a commutative monoid `M` and `T` is finitely generated, then
`MonoidAlgebra.mapDomainRingHom R (Submonoid.inclusion hST)` is a finite ring homomorphism over any
commutative ring `R`. -/
@[to_additive (dont_translate := R)
  /-- If `S ≤ T ≤ S.nsmulSaturation` in a commutative additive monoid `M` and `T` is finitely
  generated, then `AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hST)` is a finite
  ring homomorphism over any commutative ring `R`. -/]
theorem finite_mapDomainRingHom_inclusion_of_le_powSaturation {M : Type*} [CommMonoid M]
    {S T : Submonoid M} (hT : T.FG) (R : Type*) [CommRing R] (hST : S ≤ T)
    (hTS : T ≤ S.powSaturation) :
    (MonoidAlgebra.mapDomainRingHom R (Submonoid.inclusion hST)).Finite :=
  hT.moduleFinite_mapDomainRingHom_inclusion_of_le_powSaturation R hST hTS

end Submonoid.FG

namespace AddSubmonoid.FG

open AddMonoidAlgebra

/-- For a finitely generated submonoid `S` of a free abelian group `L`, `R[S.nsmulSaturation]` is
a finite `R[S]`-algebra over any commutative ring `R`. -/
theorem finite_mapDomainRingHom_inclusion_nsmulSaturation {L : Type*} [AddCommGroup L]
    [Module.Free ℤ L] {S : AddSubmonoid L} (hS : S.FG) (R : Type*) [CommRing R] :
    (mapDomainRingHom R (AddSubmonoid.inclusion S.le_nsmulSaturation)).Finite :=
  hS.nsmulSaturation.finite_mapDomainRingHom_inclusion_of_le_nsmulSaturation R
    S.le_nsmulSaturation le_rfl

/-- For a finitely generated submonoid `S` of an abelian group `G`, the algebra of the saturation
of `S` inside `AddSubgroup.closure (S : Set G)` is a finite `R[S]`-algebra over any commutative
ring `R`. -/
theorem finite_mapDomainRingHom_inclusion_nsmulSaturation_inf_closure {G : Type*} [AddCommGroup G]
    {S : AddSubmonoid G} (hS : S.FG) (R : Type*) [CommRing R] :
    (mapDomainRingHom R
      (AddSubmonoid.inclusion (le_inf S.le_nsmulSaturation AddSubgroup.subset_closure))).Finite :=
  hS.nsmulSaturation_inf_closure.finite_mapDomainRingHom_inclusion_of_le_nsmulSaturation R
    (le_inf S.le_nsmulSaturation AddSubgroup.subset_closure) inf_le_left

end AddSubmonoid.FG
