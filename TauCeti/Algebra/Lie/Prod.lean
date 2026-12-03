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

* `TauCeti.LieModuleHom.fst` and `TauCeti.LieModuleHom.snd`: the two projections.
* `TauCeti.LieModuleHom.inl` and `TauCeti.LieModuleHom.inr`: the two inclusions.
* `TauCeti.LieModuleHom.prod`: the pairing of two morphisms with the same domain.
* `TauCeti.LieModuleHom.prodEquiv`: pairing is a linear equivalence onto the morphisms into the
  product.
* `LieSubmodule.prodFst` and `LieSubmodule.prodSnd`: the projections of a product Lie submodule.
  A nonzero coordinate guarantees surjectivity onto an irreducible factor.
* `TauCeti.LieModuleEquiv.prodComm`: swapping the factors is an equivalence.
* `TauCeti.lie_prod_apply`: the componentwise bracket on a product.
* `LieHom.prodRepresentation`: the product of two explicit Lie representations.
* `LieHom.piRepresentation`: the product of a family of explicit Lie representations.
* `LieIdeal.prodEquivOfIsCompl`: for complementary ideals `I` and `J` of a Lie algebra `L`,
  addition `I × J ≃ₗ⁅R⁆ L`; its inverse is natural for Lie maps preserving both ideals
  (`LieIdeal.prodEquivOfIsCompl_symm_map`).
* `LieEquiv.prodCongr`: product of two Lie algebra equivalences.
* `LieEquiv.ofIsCompl`: combine automorphisms of complementary ideals into an automorphism of `L`.

## Main results

* `LieHom.mem_range_prod_iff_exists_mem_ker`: a pair with first coordinate `f x` lies in the
  joint image precisely when the difference of the second coordinates lies in the image of `ker f`.
* `LieHom.prod_surjective_iff`: the joint map is surjective precisely when both maps are
  surjective and the second map sends the kernel of the first onto its whole target.
-/

public section

namespace TauCeti

universe u v w w₁

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N]

namespace Prod

/-- The componentwise bracket makes the product of two `L`-modules an `L`-module. -/
instance instLieRingModule : LieRingModule L (M × N) where
  bracket x p := (⁅x, p.1⁆, ⁅x, p.2⁆)
  add_lie x y p := Prod.ext (add_lie x y p.1) (add_lie x y p.2)
  lie_add x p q := Prod.ext (lie_add x p.1 q.1) (lie_add x p.2 q.2)
  leibniz_lie x y p := Prod.ext (leibniz_lie x y p.1) (leibniz_lie x y p.2)

instance instLieModule [LieAlgebra R L] [LieModule R L M] [LieModule R L N] :
    LieModule R L (M × N) where
  smul_lie t x p := Prod.ext (smul_lie t x p.1) (smul_lie t x p.2)
  lie_smul t x p := Prod.ext (lie_smul t x p.1) (lie_smul t x p.2)

end Prod

@[simp]
theorem lie_prod_apply (x : L) (p : M × N) : ⁅x, p⁆ = (⁅x, p.1⁆, ⁅x, p.2⁆) := rfl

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
  { LinearMap.inl R M N with map_lie' := by simp [lie_prod_apply] }

/-- The inclusion of the second factor into a product of Lie modules. -/
def inr : N →ₗ⁅R,L⁆ M × N :=
  { LinearMap.inr R M N with map_lie' := by simp [lie_prod_apply] }

variable {R L M N}
variable {P : Type*} [AddCommGroup P] [Module R P] [LieRingModule L P]

/-- Pair two morphisms of Lie modules with the same domain. -/
def prod (f : P →ₗ⁅R,L⁆ M) (g : P →ₗ⁅R,L⁆ N) : P →ₗ⁅R,L⁆ M × N :=
  { LinearMap.prod f g with map_lie' := by simp [lie_prod_apply] }

@[simp] theorem fst_apply (p : M × N) : fst R L M N p = p.1 := (rfl)

@[simp] theorem snd_apply (p : M × N) : snd R L M N p = p.2 := (rfl)

@[simp] theorem inl_apply (m : M) : inl R L M N m = (m, 0) := (rfl)

@[simp] theorem inr_apply (n : N) : inr R L M N n = (0, n) := (rfl)

@[simp] theorem prod_apply (f : P →ₗ⁅R,L⁆ M) (g : P →ₗ⁅R,L⁆ N) (p : P) :
    prod f g p = (f p, g p) := by
  exact LinearMap.prod_apply (f : P →ₗ[R] M) (g : P →ₗ[R] N) p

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

/-- Swapping the factors is an equivalence of product Lie modules. -/
def prodComm : (M × N) ≃ₗ⁅R,L⁆ (N × M) where
  __ := LinearEquiv.prodComm R M N
  map_lie' := by simp [lie_prod_apply]

@[simp]
theorem prodComm_apply (p : M × N) : prodComm (R := R) (L := L) p = p.swap :=
  LinearEquiv.prodComm_apply R M N p

@[simp]
theorem coe_prodComm_apply (p : M × N) :
    ((prodComm (R := R) (L := L) : (M × N) ≃ₗ⁅R,L⁆ (N × M)) :
      M × N →ₗ⁅R,L⁆ N × M) p = p.swap :=
  prodComm_apply p

end LieModuleEquiv

/-- Swapping the factors of a product of Lie modules sends the Lie submodule spanned by `(v, w)` to
the Lie submodule spanned by `(w, v)`. -/
@[simp]
theorem map_lieSpan_diagonal_prodComm {v : M} {w : N} :
    (LieSubmodule.lieSpan R L {((v, w) : M × N)}).map
        ((LieModuleEquiv.prodComm (R := R) (L := L) : (M × N) ≃ₗ⁅R,L⁆ (N × M)) :
          M × N →ₗ⁅R,L⁆ N × M) =
      LieSubmodule.lieSpan R L {((w, v) : N × M)} := by
  apply le_antisymm
  · rw [LieSubmodule.map_le_iff_le_comap, LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact LieSubmodule.subset_lieSpan (by simp)
  · rw [LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact (LieSubmodule.mem_map _).mpr
      ⟨(v, w), LieSubmodule.subset_lieSpan rfl, by simp⟩

/-- Swapping the components of a pair in the Lie submodule spanned by `(v, w)` gives a pair in the
Lie submodule spanned by `(w, v)`. -/
theorem prodComm_mem_lieSpan_diagonal {v : M} {w : N}
    {p : M × N} (hp : p ∈ LieSubmodule.lieSpan R L {((v, w) : M × N)}) :
    p.swap ∈ LieSubmodule.lieSpan R L {((w, v) : N × M)} := by
  have hmap := LieSubmodule.mem_map_of_mem
    (f := ((LieModuleEquiv.prodComm (R := R) (L := L) : (M × N) ≃ₗ⁅R,L⁆ (N × M)) :
      M × N →ₗ⁅R,L⁆ N × M)) hp
  rw [map_lieSpan_diagonal_prodComm] at hmap
  simpa using hmap

/-- A Lie submodule of a product that contains both factors whole is the whole product. -/
theorem eq_top_of_comap_inl_eq_top_of_comap_inr_eq_top {S : LieSubmodule R L (M × N)}
    (hl : S.comap (LieModuleHom.inl R L M N) = ⊤)
    (hr : S.comap (LieModuleHom.inr R L M N) = ⊤) :
    S = ⊤ := by
  refine eq_top_iff.mpr fun p _ ↦ ?_
  have hp1 : p.1 ∈ S.comap (LieModuleHom.inl R L M N) := by
    rw [hl]; exact LieSubmodule.mem_top _
  have hp2 : p.2 ∈ S.comap (LieModuleHom.inr R L M N) := by
    rw [hr]; exact LieSubmodule.mem_top _
  have h1 : ((p.1, 0) : M × N) ∈ S := by
    simpa only [LieSubmodule.mem_comap, LieModuleHom.inl_apply] using hp1
  have h2 : ((0, p.2) : M × N) ∈ S := by
    simpa only [LieSubmodule.mem_comap, LieModuleHom.inr_apply] using hp2
  have hsum : ((p.1, 0) : M × N) + (0, p.2) = p := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  exact hsum ▸ add_mem h1 h2

/-- If `v ≠ 0` and the Lie submodule spanned by `(v, w)` contains `(0, w)`, then it contains
`(v, 0)`, hence — by irreducibility of `M` — the whole first factor. -/
theorem comap_lieSpan_diagonal_inl_eq_top_of_mem [LieModule.IsIrreducible R L M]
    {v : M} {w : N} (hv : v ≠ 0)
    (hw : ((0, w) : M × N) ∈ LieSubmodule.lieSpan R L {((v, w) : M × N)}) :
    (LieSubmodule.lieSpan R L {((v, w) : M × N)}).comap (LieModuleHom.inl R L M N) = ⊤ := by
  have hvw : ((v, w) : M × N) ∈ LieSubmodule.lieSpan R L {((v, w) : M × N)} :=
    LieSubmodule.subset_lieSpan rfl
  have hv' : ((v, 0) : M × N) ∈ LieSubmodule.lieSpan R L {((v, w) : M × N)} := by
    have hsub := sub_mem hvw hw
    rwa [Prod.mk_sub_mk, sub_zero, sub_self] at hsub
  refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ hv ?_
  have hmem : v ∈
      (LieSubmodule.lieSpan R L {((v, w) : M × N)}).comap (LieModuleHom.inl R L M N) := by
    simpa only [LieSubmodule.mem_comap, LieModuleHom.inl_apply] using hv'
  rw [hbot] at hmem
  simpa using hmem

end TauCeti

namespace LieSubmodule

universe u v w w₁

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
variable [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- The first projection of a Lie submodule of a product. -/
def prodFst (S : LieSubmodule R L (M × N)) : S →ₗ⁅R,L⁆ M :=
  (TauCeti.LieModuleHom.fst R L M N).comp S.incl

/-- The second projection of a Lie submodule of a product. -/
def prodSnd (S : LieSubmodule R L (M × N)) : S →ₗ⁅R,L⁆ N :=
  (TauCeti.LieModuleHom.snd R L M N).comp S.incl

@[simp]
theorem prodFst_apply (S : LieSubmodule R L (M × N)) (p : S) :
    S.prodFst p = (p : M × N).1 := by
  simp only [prodFst, LieModuleHom.comp_apply, incl_apply, TauCeti.LieModuleHom.fst_apply]

@[simp]
theorem prodSnd_apply (S : LieSubmodule R L (M × N)) (p : S) :
    S.prodSnd p = (p : M × N).2 := by
  simp only [prodSnd, LieModuleHom.comp_apply, incl_apply, TauCeti.LieModuleHom.snd_apply]

/-- A Lie submodule of a product projects onto an irreducible first factor if it contains a pair
with nonzero first coordinate. -/
theorem prodFst_surjective_of_mem_of_ne_zero [LieModule.IsIrreducible R L M]
    (S : LieSubmodule R L (M × N)) {m : M} {n : N} (hmn : (m, n) ∈ S) (hm : m ≠ 0) :
    Function.Surjective S.prodFst := by
  refine (LieModuleHom.range_eq_top _).mp ?_
  refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot => hm ?_
  have hmem : m ∈ LieModuleHom.range S.prodFst := ⟨⟨(m, n), hmn⟩, by simp⟩
  simpa only [hbot, mem_bot] using hmem

/-- A Lie submodule of a product projects onto an irreducible second factor if it contains a pair
with nonzero second coordinate. -/
theorem prodSnd_surjective_of_mem_of_ne_zero [LieModule.IsIrreducible R L N]
    (S : LieSubmodule R L (M × N)) {m : M} {n : N} (hmn : (m, n) ∈ S) (hn : n ≠ 0) :
    Function.Surjective S.prodSnd := by
  refine (LieModuleHom.range_eq_top _).mp ?_
  refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot => hn ?_
  have hmem : n ∈ LieModuleHom.range S.prodSnd := ⟨⟨(m, n), hmn⟩, by simp⟩
  simpa only [hbot, mem_bot] using hmem

end LieSubmodule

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
    have ha : f y = f x := congrArg Prod.fst hy
    have hb : g y = b := congrArg Prod.snd hy
    refine ⟨⟨y - x, f.mem_ker.mpr (by rw [map_sub, ha, sub_self])⟩, ?_⟩
    exact (map_sub g y x).trans (congrArg (· - g x) hb)
  · rintro ⟨k, hk⟩
    refine ⟨k + x, Prod.ext ?_ ?_⟩
    · exact (map_add f (k : D) x).trans (by rw [f.mem_ker.mp k.property, zero_add])
    · exact (map_add g (k : D) x).trans (by rw [hk, sub_add_cancel])

/-- Two Lie homomorphisms jointly surject onto the product precisely when both are surjective
and the second sends the kernel of the first onto the second factor as a Lie ideal. -/
theorem prod_surjective_iff {R D L₁ L₂ : Type*} [CommRing R] [LieRing D] [LieAlgebra R D]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (f : D →ₗ⁅R⁆ L₁) (g : D →ₗ⁅R⁆ L₂) :
    Function.Surjective (f.prod g) ↔
      Function.Surjective f ∧ Function.Surjective g ∧ f.ker.map g = ⊤ := by
  constructor
  · intro hp
    refine ⟨fun a ↦ ?_, fun b ↦ ?_, top_unique fun b _ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hp (a, 0)
      exact ⟨x, congrArg Prod.fst hx⟩
    · obtain ⟨x, hx⟩ := hp (0, b)
      exact ⟨x, congrArg Prod.snd hx⟩
    · obtain ⟨x, hx⟩ := hp (0, b)
      have hker := f.mem_ker.mpr (congrArg Prod.fst hx)
      have hxb : g x = b := congrArg Prod.snd hx
      exact hxb ▸ LieIdeal.mem_map (f := g) hker
  · rintro ⟨hf, hg, h⟩ ⟨a, b⟩
    obtain ⟨x, rfl⟩ := hf a
    apply ((f.prod g).mem_range _).mp
    apply (mem_range_prod_iff_exists_mem_ker f g x b).mpr
    exact LieIdeal.mem_map_of_surjective hg (by rw [h]; exact LieSubmodule.mem_top _)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w₁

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
  toFun x :=
    { toFun := fun m j ↦ rho j x (m j)
      map_add' := fun m n ↦ by ext j; exact (rho j x).map_add (m j) (n j)
      map_smul' := fun r m ↦ by ext j; exact (rho j x).map_smul r (m j) }
  map_add' x y := by ext m j; exact LinearMap.congr_fun (map_add (rho j) x y) (m j)
  map_smul' r x := by ext m j; exact LinearMap.congr_fun (map_smul (rho j) r x) (m j)
  map_lie' {x y} := by
    ext m j
    -- The action is a nested linear-map structure literal; expose its coordinatewise
    -- composition so that the corresponding coordinate representation law applies.
    change rho j ⁅x, y⁆ (m j) =
      rho j x (rho j y (m j)) - rho j y (rho j x (m j))
    simpa only [LieRing.of_associative_ring_bracket, mul_apply_eq_comp,
      LinearMap.sub_apply] using LinearMap.congr_fun (map_lie (rho j) x y) (m j)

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
  apply le_antisymm
  · refine le_iInf fun j x hx ↦ ?_
    rw [LieHom.mem_ker] at hx ⊢
    apply LinearMap.ext
    intro v
    have h := congrArg (fun f : Module.End R ((j : I) → V j) ↦
      f (Function.update 0 j v) j) hx
    simpa [piRepresentation_apply] using h
  · intro x hx
    rw [LieHom.mem_ker]
    apply LinearMap.ext
    intro m
    funext j
    have hxj : x ∈ (rho j).ker := (iInf_le (fun k ↦ (rho k).ker) j) hx
    rw [LieHom.mem_ker] at hxj
    simpa only [piRepresentation_apply, LinearMap.zero_apply, Pi.zero_apply] using
      LinearMap.congr_fun hxj (m j)

/-- A family product representation is faithful exactly when its coordinate kernels have trivial
intersection. -/
theorem piRepresentation_injective_iff
    (rho : (j : I) → L →ₗ⁅R⁆ Module.End R (V j)) :
    Function.Injective (piRepresentation rho) ↔ (⨅ j, (rho j).ker) = ⊥ := by
  rw [← LieHom.ker_eq_bot, ker_piRepresentation]

end Pi

end LieHom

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
  ((LieIdeal.prodEquivOfIsCompl I J h).symm.trans (θI.prodCongr θJ)).trans
    (LieIdeal.prodEquivOfIsCompl I J h)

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
