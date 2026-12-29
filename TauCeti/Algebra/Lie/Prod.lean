/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Hom

import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Lie.Faithful

/-!
# Products of Lie modules and Lie algebras

Mathlib gives the product of two Lie *algebras* its Lie ring structure
(`Mathlib/Algebra/Lie/Prod.lean`) and the direct sum of a *family* of Lie modules its Lie module
structure (`Mathlib/Algebra/Lie/DirectSum.lean`), but not the binary product of two Lie modules over
a fixed Lie algebra. This file supplies it: for `L`-modules `M` and `N`, the componentwise bracket
makes `M × N` an `L`-module, and the four maps `fst`, `snd`, `inl`, `inr` are morphisms of
`L`-modules.

The binary product is what an argument comparing two Lie modules of *different* types needs: the
direct sum `⨁ i, M i` of a family forces all the summands into one universe, whereas `M × N` does
not. The first consumer is the uniqueness of the irreducible highest weight module of a given
weight, which compares two such modules by cutting out the graph of an isomorphism inside their
product.

The file also packages product and direct-sum equivalences for Lie algebras: products of Lie
algebra equivalences (`LieEquiv.prodCongr`), the identification `I × J ≃ₗ⁅R⁆ L` for complementary
ideals (`LieIdeal.prodEquivOfIsCompl`), and combining automorphisms on complementary ideals
(`LieEquiv.ofIsCompl`).

## Main definitions

* `LieModuleHom.fst` and `LieModuleHom.snd`: the two projections.
* `LieModuleHom.inl` and `LieModuleHom.inr`: the two inclusions.
* `LieModuleHom.prod`: the pairing of two morphisms with the same domain.
* `LieModuleHom.prodEquiv`: pairing is a linear equivalence onto the morphisms into the product.
* `LieModuleEquiv.prodComm`: swapping the factors is an equivalence.
* `LieSubmodule.prodFst` and `LieSubmodule.prodSnd`: the projections of a product Lie submodule.
* `TauCeti.lie_prod_apply`: the componentwise bracket on a product.
* `LieHom.prodRepresentation`: the product of two explicit Lie representations.
* `LieHom.piRepresentation`: the product of a family of explicit Lie representations.
* `LieIdeal.prodEquivOfIsCompl`: for complementary ideals `I` and `J` of a Lie algebra `L`,
  addition `I × J ≃ₗ⁅R⁆ L`; its inverse is natural for Lie maps preserving both ideals
  (`LieIdeal.prodEquivOfIsCompl_symm_map`).
* `LieEquiv.prodCongr`: product of two Lie algebra equivalences.
* `LieEquiv.ofIsCompl`: combine automorphisms of complementary ideals into an automorphism of `L`.

## Main results

* `LieSubmodule.eq_top_iff_comap_inl_and_comap_inr`: a product Lie submodule is `⊤` precisely when
  its preimages along both inclusions are `⊤`.
* `LieSubmodule.comap_inl_eq_top_iff`, `LieSubmodule.comap_inr_eq_top_iff`,
  `LieSubmodule.prodFst_surjective_iff`, and `LieSubmodule.prodSnd_surjective_iff`: criteria for
  containment of, or surjectivity onto, an irreducible factor.
* `LieHom.mem_range_prod_iff_exists_mem_ker`: a pair with first coordinate `f x` lies in the
  joint image precisely when the difference of the second coordinates lies in the image of `ker f`.
* `LieHom.prod_surjective_iff`: the joint map is surjective precisely when both maps are
  surjective and the second map sends the kernel of the first onto its whole target.
-/

public section

universe u v w w₁

/-! ### Product of two Lie modules -/

namespace TauCeti

section LieRingModule

variable {L : Type v} {M : Type w} {N : Type w₁}
variable [LieRing L] [AddCommGroup M] [LieRingModule L M] [AddCommGroup N] [LieRingModule L N]

namespace Prod

/-- The componentwise bracket makes the product of two `L`-modules an `L`-module. -/
instance instLieRingModule : LieRingModule L (M × N) where
  bracket x p := (⁅x, p.1⁆, ⁅x, p.2⁆)
  add_lie x y p := Prod.ext (add_lie x y p.1) (add_lie x y p.2)
  lie_add x p q := Prod.ext (lie_add x p.1 q.1) (lie_add x p.2 q.2)
  leibniz_lie x y p := Prod.ext (leibniz_lie x y p.1) (leibniz_lie x y p.2)

instance instLieModule {R : Type u} [CommRing R] [LieAlgebra R L]
    [Module R M] [LieModule R L M] [Module R N] [LieModule R L N] :
    LieModule R L (M × N) where
  smul_lie t x p := Prod.ext (smul_lie t x p.1) (smul_lie t x p.2)
  lie_smul t x p := Prod.ext (lie_smul t x p.1) (lie_smul t x p.2)

end Prod

@[simp]
theorem lie_prod_apply (x : L) (p : M × N) : ⁅x, p⁆ = (⁅x, p.1⁆, ⁅x, p.2⁆) := (rfl)

end LieRingModule

end TauCeti

section LieModuleMorphisms

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N]

namespace LieModuleHom

variable (R L M N)

/-- The projection of a product of Lie modules onto its first factor. -/
def fst : M × N →ₗ⁅R,L⁆ M :=
  { LinearMap.fst R M N with map_lie' := rfl }

/-- The projection of a product of Lie modules onto its second factor. -/
def snd : M × N →ₗ⁅R,L⁆ N :=
  { LinearMap.snd R M N with map_lie' := rfl }

/-- The inclusion of the first factor into a product of Lie modules. -/
def inl : M →ₗ⁅R,L⁆ M × N :=
  { LinearMap.inl R M N with map_lie' := by simp [TauCeti.lie_prod_apply] }

/-- The inclusion of the second factor into a product of Lie modules. -/
def inr : N →ₗ⁅R,L⁆ M × N :=
  { LinearMap.inr R M N with map_lie' := by simp [TauCeti.lie_prod_apply] }

variable {R L M N}
variable {P : Type*} [AddCommGroup P] [Module R P] [LieRingModule L P]

/-- Pair two morphisms of Lie modules with the same domain. -/
def prod (f : P →ₗ⁅R,L⁆ M) (g : P →ₗ⁅R,L⁆ N) : P →ₗ⁅R,L⁆ M × N :=
  { LinearMap.prod f g with map_lie' := by simp [TauCeti.lie_prod_apply] }

@[simp] theorem fst_apply (p : M × N) : fst R L M N p = p.1 := (rfl)

@[simp] theorem snd_apply (p : M × N) : snd R L M N p = p.2 := (rfl)

@[simp] theorem inl_apply (m : M) : inl R L M N m = (m, 0) := (rfl)

@[simp] theorem inr_apply (n : N) : inr R L M N n = (0, n) := (rfl)

@[simp] theorem prod_apply (f : P →ₗ⁅R,L⁆ M) (g : P →ₗ⁅R,L⁆ N) (p : P) :
    prod f g p = (f p, g p) :=
  LinearMap.prod_apply (f : P →ₗ[R] M) (g : P →ₗ[R] N) p

@[simp]
theorem fst_prod (f : P →ₗ⁅R,L⁆ M) (g : P →ₗ⁅R,L⁆ N) :
    (fst R L M N).comp (prod f g) = f := by
  ext p
  simp

@[simp]
theorem snd_prod (f : P →ₗ⁅R,L⁆ M) (g : P →ₗ⁅R,L⁆ N) :
    (snd R L M N).comp (prod f g) = g := by
  ext p
  simp

/-- A morphism into a product of Lie modules is the pairing of its two components. -/
@[simp]
theorem prod_fst_comp_snd_comp (f : P →ₗ⁅R,L⁆ M × N) :
    prod ((fst R L M N).comp f) ((snd R L M N).comp f) = f :=
  LieModuleHom.ext fun _ ↦ by simp

variable [LieAlgebra R L] [LieModule R L M] [LieModule R L N]

variable (R L M N P) in
/-- **The universal property of the binary product of Lie modules**: pairing is a linear
equivalence between pairs of morphisms `P → M`, `P → N` and morphisms `P → M × N`. Its inverse
takes the two components. -/
def prodEquiv : ((P →ₗ⁅R,L⁆ M) × (P →ₗ⁅R,L⁆ N)) ≃ₗ[R] (P →ₗ⁅R,L⁆ M × N) where
  toFun g := prod g.1 g.2
  map_add' _ _ := LieModuleHom.ext fun _ ↦ by simp
  map_smul' _ _ := LieModuleHom.ext fun _ ↦ by simp
  invFun f := ((fst R L M N).comp f, (snd R L M N).comp f)
  left_inv g := by simp
  right_inv f := prod_fst_comp_snd_comp f

@[simp]
theorem prodEquiv_apply (g : (P →ₗ⁅R,L⁆ M) × (P →ₗ⁅R,L⁆ N)) :
    prodEquiv R L M N P g = prod g.1 g.2 :=
  (rfl)

@[simp]
theorem prodEquiv_symm_apply (f : P →ₗ⁅R,L⁆ M × N) :
    (prodEquiv R L M N P).symm f = ((fst R L M N).comp f, (snd R L M N).comp f) :=
  (rfl)

end LieModuleHom

namespace LieModuleEquiv

variable (R L M N) in
/-- Swapping the factors is an equivalence of product Lie modules. -/
def prodComm : (M × N) ≃ₗ⁅R,L⁆ (N × M) where
  __ := LinearEquiv.prodComm R M N
  map_lie' := by simp [TauCeti.lie_prod_apply]

@[simp]
theorem prodComm_apply (p : M × N) : prodComm R L M N p = p.swap :=
  LinearEquiv.prodComm_apply R M N p

@[simp]
theorem prodComm_symm : (prodComm R L M N).symm = prodComm R L N M :=
  LieModuleEquiv.ext _ _ fun _ ↦ (prodComm R L M N).symm_apply_eq.2 (by simp)

end LieModuleEquiv

end LieModuleMorphisms

/-! ### Lie submodules of a product -/

namespace LieSubmodule

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- A pair lies in the image of a product Lie submodule under `LieModuleEquiv.prodComm` if and
only if its swapped pair lies in the submodule. -/
theorem mem_map_prodComm_iff (S : LieSubmodule R L (M × N)) {q : N × M} :
    q ∈ S.map (LieModuleEquiv.prodComm R L M N : M × N →ₗ⁅R,L⁆ N × M) ↔ q.swap ∈ S := by
  rw [LieSubmodule.mem_map]
  refine ⟨?_, fun hq ↦ ⟨q.swap, hq, by simp⟩⟩
  rintro ⟨p, hp, hpq⟩
  have hEq : q.swap = p := by
    have := congrArg Prod.swap hpq
    simpa using this.symm
  exact hEq ▸ hp

/-- A Lie submodule of a product is the whole product if and only if its preimages along both
factor inclusions are the whole factors. -/
theorem eq_top_iff_comap_inl_and_comap_inr (S : LieSubmodule R L (M × N)) :
    S = ⊤ ↔ S.comap (LieModuleHom.inl R L M N) = ⊤ ∧ S.comap (LieModuleHom.inr R L M N) = ⊤ := by
  refine ⟨by rintro rfl; exact ⟨by ext; simp, by ext; simp⟩,
    fun ⟨hl, hr⟩ ↦ eq_top_iff.mpr fun p _ ↦ ?_⟩
  have h1 : ((p.1, 0) : M × N) ∈ S := by
    have hp1 : p.1 ∈ S.comap (LieModuleHom.inl R L M N) := hl ▸ LieSubmodule.mem_top p.1
    simpa [LieSubmodule.mem_comap] using hp1
  have h2 : ((0, p.2) : M × N) ∈ S := by
    have hp2 : p.2 ∈ S.comap (LieModuleHom.inr R L M N) := hr ▸ LieSubmodule.mem_top p.2
    simpa [LieSubmodule.mem_comap] using hp2
  simpa using add_mem h1 h2

/-- A product Lie submodule contains the whole irreducible first factor if and only if it contains
`(m, 0)` for some nonzero `m`. -/
theorem comap_inl_eq_top_iff [LieModule.IsIrreducible R L M] (S : LieSubmodule R L (M × N)) :
    S.comap (LieModuleHom.inl R L M N) = ⊤ ↔ ∃ m : M, m ≠ 0 ∧ (m, (0 : N)) ∈ S := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, hmS⟩ ↦ ?_⟩
  · have := LieModule.nontrivial_of_isIrreducible R L M
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hm' : m ∈ S.comap (LieModuleHom.inl R L M N) := h ▸ LieSubmodule.mem_top m
    exact ⟨m, hm, by simpa [LieSubmodule.mem_comap] using hm'⟩
  · have : Nontrivial (S.comap (LieModuleHom.inl R L M N)) :=
      ⟨⟨m, by simpa [LieSubmodule.mem_comap] using hmS⟩, 0, ne_of_apply_ne Subtype.val hm⟩
    exact LieSubmodule.eq_top_of_isIrreducible R L M _

/-- A product Lie submodule contains the whole irreducible second factor if and only if it contains
`(0, n)` for some nonzero `n`. -/
theorem comap_inr_eq_top_iff [LieModule.IsIrreducible R L N] (S : LieSubmodule R L (M × N)) :
    S.comap (LieModuleHom.inr R L M N) = ⊤ ↔ ∃ n : N, n ≠ 0 ∧ ((0 : M), n) ∈ S := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn, hnS⟩ ↦ ?_⟩
  · have := LieModule.nontrivial_of_isIrreducible R L N
    obtain ⟨n, hn⟩ := exists_ne (0 : N)
    have hn' : n ∈ S.comap (LieModuleHom.inr R L M N) := h ▸ LieSubmodule.mem_top n
    exact ⟨n, hn, by simpa [LieSubmodule.mem_comap] using hn'⟩
  · have : Nontrivial (S.comap (LieModuleHom.inr R L M N)) :=
      ⟨⟨n, by simpa [LieSubmodule.mem_comap] using hnS⟩, 0, ne_of_apply_ne Subtype.val hn⟩
    exact LieSubmodule.eq_top_of_isIrreducible R L N _

/-- The first projection of a Lie submodule of a product. -/
def prodFst (S : LieSubmodule R L (M × N)) : S →ₗ⁅R,L⁆ M :=
  (LieModuleHom.fst R L M N).comp S.incl

/-- The second projection of a Lie submodule of a product. -/
def prodSnd (S : LieSubmodule R L (M × N)) : S →ₗ⁅R,L⁆ N :=
  (LieModuleHom.snd R L M N).comp S.incl

@[simp]
theorem prodFst_apply (S : LieSubmodule R L (M × N)) (p : S) :
    S.prodFst p = (p : M × N).1 := by
  simp only [prodFst, LieModuleHom.comp_apply, incl_apply, LieModuleHom.fst_apply]

@[simp]
theorem prodSnd_apply (S : LieSubmodule R L (M × N)) (p : S) :
    S.prodSnd p = (p : M × N).2 := by
  simp only [prodSnd, LieModuleHom.comp_apply, incl_apply, LieModuleHom.snd_apply]

/-- A Lie submodule of a product projects onto an irreducible first factor if and only if it
contains a pair with nonzero first coordinate. -/
theorem prodFst_surjective_iff [LieModule.IsIrreducible R L M] (S : LieSubmodule R L (M × N)) :
    Function.Surjective S.prodFst ↔ ∃ p ∈ S, p.1 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hp1⟩ ↦ ?_⟩
  · have := LieModule.nontrivial_of_isIrreducible R L M
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨p, rfl⟩ := h m
    exact ⟨p.val, p.property, by simpa using hm⟩
  · have : Nontrivial (LieModuleHom.range S.prodFst) :=
      ⟨⟨p.1, ⟨⟨p, hp⟩, by simp⟩⟩, 0, ne_of_apply_ne Subtype.val hp1⟩
    exact (LieModuleHom.range_eq_top _).mp (LieSubmodule.eq_top_of_isIrreducible R L M _)

/-- A Lie submodule of a product projects onto an irreducible second factor if and only if it
contains a pair with nonzero second coordinate. -/
theorem prodSnd_surjective_iff [LieModule.IsIrreducible R L N] (S : LieSubmodule R L (M × N)) :
    Function.Surjective S.prodSnd ↔ ∃ p ∈ S, p.2 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hp2⟩ ↦ ?_⟩
  · have := LieModule.nontrivial_of_isIrreducible R L N
    obtain ⟨n, hn⟩ := exists_ne (0 : N)
    obtain ⟨p, rfl⟩ := h n
    exact ⟨p.val, p.property, by simpa using hn⟩
  · have : Nontrivial (LieModuleHom.range S.prodSnd) :=
      ⟨⟨p.2, ⟨⟨p, hp⟩, by simp⟩⟩, 0, ne_of_apply_ne Subtype.val hp2⟩
    exact (LieModuleHom.range_eq_top _).mp (LieSubmodule.eq_top_of_isIrreducible R L N _)

end LieSubmodule

namespace TauCeti

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- Swapping the factors of a product of Lie modules sends the Lie submodule spanned by `s` to the
Lie submodule spanned by `Prod.swap '' s`. -/
@[simp]
theorem map_lieSpan_prodComm (s : Set (M × N)) :
    (LieSubmodule.lieSpan R L s).map
        (LieModuleEquiv.prodComm R L M N : M × N →ₗ⁅R,L⁆ N × M) =
      LieSubmodule.lieSpan R L (Prod.swap '' s) := by
  rw [LieSubmodule.map_lieSpan, Set.image_congr (g := Prod.swap) fun _ _ ↦ by simp]

/-- A pair lies in the Lie submodule spanned by `Prod.swap '' s` if and only if its swapped pair
lies in the Lie submodule spanned by `s`. -/
theorem mem_lieSpan_image_swap_iff {s : Set (M × N)} {q : N × M} :
    q ∈ LieSubmodule.lieSpan R L (Prod.swap '' s) ↔ q.swap ∈ LieSubmodule.lieSpan R L s := by
  rw [← map_lieSpan_prodComm, LieSubmodule.mem_map_prodComm_iff]

end TauCeti

/-! ### Range and surjectivity of paired Lie homomorphisms -/

namespace LieHom

/-- The second coordinates over `f x` in the range of a pair of Lie homomorphisms are the
translate by `g x` of the image of the kernel of `f` under `g`. -/
theorem mem_range_prod_iff_exists_mem_ker {R D L₁ L₂ : Type*} [CommRing R] [LieRing D]
    [LieAlgebra R D] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (f : D →ₗ⁅R⁆ L₁) (g : D →ₗ⁅R⁆ L₂) (x : D) (b : L₂) :
    (f x, b) ∈ (f.prod g).range ↔ ∃ k : f.ker, g k = b - g x := by
  rw [LieHom.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    rw [LieHom.prod_apply, Prod.mk.injEq] at hy
    obtain ⟨ha, hb⟩ := hy
    refine ⟨⟨y - x, f.mem_ker.mpr (by rw [map_sub, ha, sub_self])⟩, ?_⟩
    exact (map_sub g y x).trans (congrArg (· - g x) hb)
  · rintro ⟨k, hk⟩
    refine ⟨k + x, ?_⟩
    simp [f.mem_ker.mp k.property, hk]

/-- Two Lie homomorphisms jointly surject onto the product precisely when both are surjective
and the second sends the kernel of the first onto the second factor as a Lie ideal. -/
theorem prod_surjective_iff {R D L₁ L₂ : Type*} [CommRing R] [LieRing D] [LieAlgebra R D]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (f : D →ₗ⁅R⁆ L₁) (g : D →ₗ⁅R⁆ L₂) :
    Function.Surjective (f.prod g) ↔
      Function.Surjective f ∧ Function.Surjective g ∧ f.ker.map g = ⊤ := by
  constructor
  · intro hp
    have preimage (a : L₁) (b : L₂) : ∃ x, f x = a ∧ g x = b := by
      simpa only [LieHom.prod_apply, Prod.mk.injEq] using hp (a, b)
    refine ⟨fun a ↦ ?_, fun b ↦ ?_, top_unique fun b _ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := preimage a 0
      exact ⟨x, hx.1⟩
    · obtain ⟨x, hx⟩ := preimage 0 b
      exact ⟨x, hx.2⟩
    · obtain ⟨x, hx⟩ := preimage 0 b
      exact hx.2 ▸ LieIdeal.mem_map (f := g) (f.mem_ker.mpr hx.1)
  · rintro ⟨hf, hg, h⟩ ⟨a, b⟩
    obtain ⟨x, rfl⟩ := hf a
    apply ((f.prod g).mem_range _).mp
    apply (mem_range_prod_iff_exists_mem_ker f g x b).mpr
    exact LieIdeal.mem_map_of_surjective hg (by rw [h]; exact LieSubmodule.mem_top _)

/-! ### Product and family representations -/

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The product of two Lie representations, acting componentwise on the product of their
carriers. -/
def prodRepresentation (rho : L →ₗ⁅R⁆ Module.End R M)
    (sigma : L →ₗ⁅R⁆ Module.End R N) : L →ₗ⁅R⁆ Module.End R (M × N) :=
  (LinearMap.prodMapAlgHom R M N).toLieHom.comp (LieHom.prod rho sigma)

/-- The product representation acts componentwise. -/
@[simp, grind =]
theorem prodRepresentation_apply (rho : L →ₗ⁅R⁆ Module.End R M)
    (sigma : L →ₗ⁅R⁆ Module.End R N) (x : L) (p : M × N) :
    rho.prodRepresentation sigma x p = (rho x p.1, sigma x p.2) :=
  (rfl)

/-- The kernel of a product representation is the intersection of the two kernels. -/
@[simp]
theorem ker_prodRepresentation (rho : L →ₗ⁅R⁆ Module.End R M)
    (sigma : L →ₗ⁅R⁆ Module.End R N) :
    (rho.prodRepresentation sigma).ker = rho.ker ⊓ sigma.ker := by
  ext x
  simp only [LieSubmodule.mem_inf, mem_ker_iff_forall_apply_eq_zero, prodRepresentation_apply,
    Prod.forall, Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun m ↦ (h m 0).1, fun n ↦ (h 0 n).2⟩, fun h m n ↦ ⟨h.1 m, h.2 n⟩⟩

/-- A product representation is faithful exactly when the kernels of its factors are disjoint. -/
theorem prodRepresentation_injective_iff (rho : L →ₗ⁅R⁆ Module.End R M)
    (sigma : L →ₗ⁅R⁆ Module.End R N) :
    Function.Injective (rho.prodRepresentation sigma) ↔ Disjoint rho.ker sigma.ker := by
  rw [← LieHom.ker_eq_bot, ker_prodRepresentation, disjoint_iff]

section Pi

universe i w₂

variable {I : Type i} {V : I → Type w₂}
variable [(j : I) → AddCommGroup (V j)] [(j : I) → Module R (V j)]

/-- The product of a family of Lie representations, acting coordinatewise on the dependent
function space. For a finite index type, this product representation is canonically equivalent to
the corresponding finite direct-sum representation. -/
def piRepresentation (rho : (j : I) → L →ₗ⁅R⁆ Module.End R (V j)) :
    L →ₗ⁅R⁆ Module.End R ((j : I) → V j) where
  toFun x := LinearMap.piMap fun j ↦ rho j x
  map_add' x y := by ext m j; simp
  map_smul' r x := by ext m j; simp
  map_lie' {x y} := by
    ext m j
    simp [LieRing.of_associative_ring_bracket]

/-- A product representation acts coordinatewise. -/
@[simp, grind =]
theorem piRepresentation_apply (rho : (j : I) → L →ₗ⁅R⁆ Module.End R (V j))
    (x : L) (m : (j : I) → V j) (j : I) :
    piRepresentation rho x m j = rho j x (m j) :=
  (rfl)

/-- The kernel of a family product representation is the intersection of the kernels of its
coordinates. -/
@[simp]
theorem ker_piRepresentation (rho : (j : I) → L →ₗ⁅R⁆ Module.End R (V j)) :
    (piRepresentation rho).ker = ⨅ j, (rho j).ker := by
  classical
  ext x
  simp only [LieSubmodule.mem_iInf, mem_ker_iff_forall_apply_eq_zero, funext_iff,
    piRepresentation_apply, Pi.zero_apply]
  exact ⟨fun h j v ↦ by simpa using h (Pi.single j v) j, fun h m j ↦ h j (m j)⟩

/-- A family product representation is faithful exactly when its coordinate kernels have trivial
intersection. -/
theorem piRepresentation_injective_iff
    (rho : (j : I) → L →ₗ⁅R⁆ Module.End R (V j)) :
    Function.Injective (piRepresentation rho) ↔ (⨅ j, (rho j).ker) = ⊥ := by
  rw [← LieHom.ker_eq_bot, ker_piRepresentation]

end Pi

end LieHom

/-! ### Complementary ideals and product equivalences of Lie algebras -/

namespace LieIdeal

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

variable (I J : LieIdeal R L) (h : IsCompl I J)

/-- For complementary ideals `I` and `J` of a Lie algebra `L`, addition `I × J → L` is an
equivalence of Lie algebras: the cross brackets vanish because `I ⊓ J = ⊥`. -/
noncomputable def prodEquivOfIsCompl : (I × J) ≃ₗ⁅R⁆ L :=
  { Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule
      (LieSubmodule.isCompl_toSubmodule.mpr h) with
    map_lie' := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
        Submodule.coe_prodEquivOfIsCompl', LieAlgebra.Prod.bracket_apply, lie_add, add_lie,
        lie_eq_zero_of_disjoint h.disjoint a.property d.property,
        lie_eq_zero_of_disjoint h.symm.disjoint b.property c.property]
      abel }

/-- `prodEquivOfIsCompl` is addition. -/
@[simp]
theorem prodEquivOfIsCompl_apply (p : I × J) : prodEquivOfIsCompl I J h p = (p.1 : L) + p.2 :=
  (rfl)

/-- The inverse of `prodEquivOfIsCompl` on an element of the first ideal. -/
@[simp]
theorem prodEquivOfIsCompl_symm_apply_left (x : I) : (prodEquivOfIsCompl I J h).symm x = (x, 0) :=
  (prodEquivOfIsCompl I J h).symm_apply_eq.2 <| by simp

/-- The inverse of `prodEquivOfIsCompl` on an element of the second ideal. -/
@[simp]
theorem prodEquivOfIsCompl_symm_apply_right (x : J) :
    (prodEquivOfIsCompl I J h).symm x = (0, x) :=
  (prodEquivOfIsCompl I J h).symm_apply_eq.2 <| by simp

/-- The two components of the inverse of `prodEquivOfIsCompl` add up to the original element. -/
@[simp]
theorem prodEquivOfIsCompl_symm_fst_add_snd (x : L) :
    (((prodEquivOfIsCompl I J h).symm x).1 : L) + ((prodEquivOfIsCompl I J h).symm x).2 = x := by
  rw [← prodEquivOfIsCompl_apply I J h, LieEquiv.apply_symm_apply]

/-- The inverse of `prodEquivOfIsCompl` composed with the inclusion of the first ideal is the first
factor inclusion. -/
@[simp]
theorem prodEquivOfIsCompl_symm_comp_incl_left :
    (prodEquivOfIsCompl I J h).symm.toLieHom.comp I.incl = LieHom.inl R I J := by
  ext x <;> simp

/-- The inverse of `prodEquivOfIsCompl` composed with the inclusion of the second ideal is the
second factor inclusion. -/
@[simp]
theorem prodEquivOfIsCompl_symm_comp_incl_right :
    (prodEquivOfIsCompl I J h).symm.toLieHom.comp J.incl = LieHom.inr R I J := by
  ext x <;> simp

/-- The inverse of `prodEquivOfIsCompl` is natural for Lie maps `f` sending `I` into `I'` and `J`
into `J'`: it acts on the components through the restrictions of `f`. -/
theorem prodEquivOfIsCompl_symm_map {I' J' : LieIdeal R L'} (h' : IsCompl I' J')
    (f : L →ₗ⁅R⁆ L') (hI : ∀ x ∈ I, f x ∈ I') (hJ : ∀ x ∈ J, f x ∈ J') (x : L) :
    (prodEquivOfIsCompl I' J' h').symm (f x) =
      (f.restrictIdeal hI ((prodEquivOfIsCompl I J h).symm x).1,
        f.restrictIdeal hJ ((prodEquivOfIsCompl I J h).symm x).2) := by
  rw [LieEquiv.symm_apply_eq, prodEquivOfIsCompl_apply, LieHom.coe_restrictIdeal_apply,
    LieHom.coe_restrictIdeal_apply, ← map_add, prodEquivOfIsCompl_symm_fst_add_snd]

end LieIdeal

namespace LieEquiv

variable {R L L₁ L₂ L₃ L₄ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
  [LieRing L₃] [LieAlgebra R L₃] [LieRing L₄] [LieAlgebra R L₄]

/-- The product of two Lie algebra equivalences. -/
def prodCongr (e₁ : L₁ ≃ₗ⁅R⁆ L₂) (e₂ : L₃ ≃ₗ⁅R⁆ L₄) : (L₁ × L₃) ≃ₗ⁅R⁆ (L₂ × L₄) where
  __ := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_lie' {p q} := Prod.ext (e₁.map_lie p.1 q.1) (e₂.map_lie p.2 q.2)

/-- `prodCongr` acts componentwise. -/
@[simp]
theorem prodCongr_apply (e₁ : L₁ ≃ₗ⁅R⁆ L₂) (e₂ : L₃ ≃ₗ⁅R⁆ L₄) (p : L₁ × L₃) :
    e₁.prodCongr e₂ p = (e₁ p.1, e₂ p.2) :=
  LinearEquiv.prodCongr_apply e₁.toLinearEquiv e₂.toLinearEquiv p

/-- The inverse of `prodCongr` is the product of the inverses. -/
@[simp]
theorem prodCongr_symm (e₁ : L₁ ≃ₗ⁅R⁆ L₂) (e₂ : L₃ ≃ₗ⁅R⁆ L₄) :
    (e₁.prodCongr e₂).symm = e₁.symm.prodCongr e₂.symm :=
  LieEquiv.toLinearEquiv_injective (LinearEquiv.prodCongr_symm e₁.toLinearEquiv e₂.toLinearEquiv)

/-- Combine automorphisms of two complementary ideals `I` and `J` into an automorphism of `L`. -/
noncomputable def ofIsCompl {I J : LieIdeal R L} (h : IsCompl I J)
    (θI : I ≃ₗ⁅R⁆ I) (θJ : J ≃ₗ⁅R⁆ J) : L ≃ₗ⁅R⁆ L :=
  (LieIdeal.prodEquivOfIsCompl I J h).conj (θI.prodCongr θJ)

/-- The inverse of `ofIsCompl` combines the inverses of its factors. -/
@[simp]
theorem ofIsCompl_symm {I J : LieIdeal R L} (h : IsCompl I J)
    (θI : I ≃ₗ⁅R⁆ I) (θJ : J ≃ₗ⁅R⁆ J) :
    (ofIsCompl h θI θJ).symm = ofIsCompl h θI.symm θJ.symm := by
  simp [ofIsCompl]

/-- `ofIsCompl` acts as `θI` on `I`. -/
@[simp]
theorem ofIsCompl_apply_left {I J : LieIdeal R L} (h : IsCompl I J)
    (θI : I ≃ₗ⁅R⁆ I) (θJ : J ≃ₗ⁅R⁆ J) (x : I) :
    ofIsCompl h θI θJ (x : L) = θI x := by
  simp [ofIsCompl]

/-- `ofIsCompl` acts as `θJ` on `J`. -/
@[simp]
theorem ofIsCompl_apply_right {I J : LieIdeal R L} (h : IsCompl I J)
    (θI : I ≃ₗ⁅R⁆ I) (θJ : J ≃ₗ⁅R⁆ J) (y : J) :
    ofIsCompl h θI θJ (y : L) = θJ y := by
  simp [ofIsCompl]

/-- `ofIsCompl` is involutive if and only if both factors are involutive. -/
theorem involutive_ofIsCompl_iff {I J : LieIdeal R L} (h : IsCompl I J)
    (θI : I ≃ₗ⁅R⁆ I) (θJ : J ≃ₗ⁅R⁆ J) :
    Function.Involutive (ofIsCompl h θI θJ) ↔
      Function.Involutive θI ∧ Function.Involutive θJ := by
  constructor
  · intro hinv
    refine ⟨fun x ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩
    · simpa using hinv (x : L)
    · simpa using hinv (y : L)
  · rintro ⟨hI, hJ⟩ x
    obtain ⟨⟨a, b⟩, rfl⟩ := (LieIdeal.prodEquivOfIsCompl I J h).surjective x
    simp [map_add, hI a, hJ b]

end LieEquiv
