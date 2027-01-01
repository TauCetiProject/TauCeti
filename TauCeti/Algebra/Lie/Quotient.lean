/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Lie.Abelian
public import TauCeti.RepresentationTheory.LieHom
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Subalgebra.Automorphism

/-!
# Homomorphisms from quotients by Lie ideals

Mathlib equips the quotient of a Lie algebra by a Lie ideal with its Lie algebra structure and
provides the quotient homomorphism `LieIdeal.mkQ`, its surjectivity, and its kernel. This file
gives its universal property: a homomorphism killing the ideal factors uniquely through the
quotient. A Lie subalgebra complementary to the ideal is isomorphic to the quotient. For a
surjective homomorphism, the induced map from the quotient by its kernel is an isomorphism, which
is the first isomorphism theorem.

These declarations live in the root `LieIdeal` and `LieHom` namespaces, extending Mathlib's API
and supporting receiver notation on the ideal and the homomorphism. For a Lie submodule `P` with a
complementary submodule `N`, `LieSubmodule.quotientEquivOfIsCompl` states Mathlib's
`Submodule.quotientEquivOfIsCompl` on the Lie module quotient `M ⧸ P`. For
quotients of Lie modules, `LieSubmodule.Quotient.coe_mk'` identifies the underlying linear map of
the quotient map with the quotient map of submodules, and `LieSubmodule.Quotient.comap_map_mk'`
computes the preimage of the image of a Lie submodule. For a Lie subalgebra `H` of `L`, the quotient
`L ⧸ H.toLieSubmodule` is a Lie module of `H`, and `LieEquiv.trace_toEnd_quotient_ofSubalgebras`
compares the traces of this action along an equivalence of Lie algebras. In particular they are
invariant under a group of automorphisms that preserves `H`.

The functorial quotient-map and central-kernel API is adapted from
`Mei/Algebra/Lie/Quotient/Map.lean`, copyright (c) 2026 Mei contributors,
at commit `7f1e4c7714fb020473694755ad8748c8f15d0e7f`:
https://github.com/yuma-mizuno-lean/Mei/blob/7f1e4c7714fb020473694755ad8748c8f15d0e7f/Mei/Algebra/Lie/Quotient/Map.lean

## Main definitions

* `LieIdeal.quotEquivOfEq`: the Lie equivalence between quotients by equal ideals.
* `LieIdeal.liftQ`: the homomorphism `L ⧸ I →ₗ⁅R⁆ L'` induced by a homomorphism
  `L →ₗ⁅R⁆ L'` whose kernel contains `I`.
* `LieIdeal.factor`: the transition `L ⧸ I →ₗ⁅R⁆ L ⧸ J` between the quotients by nested ideals
  `I ≤ J`.
* `LieIdeal.quotientEquivOfIsCompl`: the isomorphism `L ⧸ I ≃ₗ⁅R⁆ S` for a Lie subalgebra `S`
  complementary to `I`.
* `LieSubmodule.quotientEquivOfIsCompl`: the linear equivalence `M ⧸ P ≃ₗ[R] N` for a Lie
  submodule `P` and a complementary submodule `N`.
* `LieHom.quotKerEquivOfSurjective`: the first isomorphism theorem, identifying the quotient of
  `L` by the kernel of a surjective homomorphism with its target.
* `LieModuleHom.quotKerEquivOfSurjective`: the same for a surjective homomorphism of Lie modules.
* `LieSubmodule.quotEquivOfEq`: the equivalence between quotients of a Lie module by equal
  submodules.

## Main results

* `LieIdeal.liftQ_mkQ`: the lifted homomorphism restricts to the original one along the quotient
  map.
* `LieIdeal.coe_liftQ`: the lifted homomorphism is `Submodule.liftQ` of the underlying linear map.
* `LieIdeal.liftQ_injective_iff` and `LieIdeal.liftQ_surjective_iff`: the lifted homomorphism is
  injective exactly when the ideal exhausts the kernel, and surjective exactly when the original
  homomorphism is.
* `LieIdeal.lieHom_qext`: two homomorphisms from the quotient are equal when they agree after the
  quotient map.
* `LieIdeal.eq_liftQ`: the lifted homomorphism is the unique such factorization.
* `LieIdeal.ker_liftQ_mkQ`: for ideals `J ≤ I`, the kernel of `L ⧸ J → L ⧸ I` is the image of `I`.
* `LieIdeal.factor_refl`, `LieIdeal.factor_comp` and `LieIdeal.factor_surjective`: the transitions
  between nested quotients are the identity at equal ideals, compose, and are surjective.
* `LieIdeal.comap_incl_le_comap_inclusion`: for `I ≤ I'` and `J ≤ J'`, the inclusion `I → I'`
  carries `J ∩ I` into `J' ∩ I'`, so it induces `I ⧸ (J ∩ I) → I' ⧸ (J' ∩ I')`.
* `LieIdeal.coe_mkQ`: the linear map underlying `LieIdeal.mkQ` is the quotient map of submodules.
* `LieSubmodule.Quotient.coe_mk'`: the same for the quotient map of a Lie module.
* `LieEquiv.trace_toEnd_quotient_ofSubalgebras`: if `e : L₁ ≃ₗ⁅R⁆ L₂` maps the Lie subalgebra `H`
  onto `K`, then the trace of `x : H` on `L₁ ⧸ H` is the trace of `e x` on `L₂ ⧸ K`.
* `LieSubalgebra.trace_toEnd_quotient_representation_apply`: if a group acts on `L` by automorphisms
  that preserve `P`, then the trace of the action of `P` on `L ⧸ P` is invariant.
* `LieIdeal.mkQ_comp_incl_surjective_iff`: a Lie subalgebra `P` maps onto `L ⧸ I` exactly when
  `I + P = L`.
* `LieIdeal.ker_mkQ_comp_incl`: the kernel of `P → L ⧸ I` is the ideal `I ∩ P` of `P`.
* `LieIdeal.isCompl_map_incl`: a complement of `I ∩ P` inside a supplement `P` of `I` is a
  complement of `I` in `L`.

The transitions `LieIdeal.factor` and their lemmas are adapted from
`Mei/Algebra/Lie/Quotient/Map.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0).
-/

public section

namespace LieIdeal

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
variable (I : LieIdeal R L)

/-- Quotienting by equal Lie ideals gives equivalent Lie algebras, refining
`Submodule.quotEquivOfEq` by retaining the Lie bracket. -/
def quotEquivOfEq (J : LieIdeal R L) (h : I = J) : (L ⧸ I) ≃ₗ⁅R⁆ L ⧸ J where
  __ := Submodule.quotEquivOfEq I.toSubmodule J.toSubmodule (congrArg LieSubmodule.toSubmodule h)
  map_lie' {x y} := by
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    -- The underlying quotient equivalence preserves representatives definitionally.
    rfl

/-- The equivalence between quotients by equal ideals preserves representatives. -/
@[simp]
theorem quotEquivOfEq_mk (J : LieIdeal R L) (h : I = J) (x : L) :
    I.quotEquivOfEq J h (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk x :=
  Submodule.quotEquivOfEq_mk _ _ (congrArg LieSubmodule.toSubmodule h) x

/-- The inverse equivalence between quotients by equal ideals preserves representatives. -/
@[simp]
theorem quotEquivOfEq_symm_mk (J : LieIdeal R L) (h : I = J) (x : L) :
    (I.quotEquivOfEq J h).symm (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk x := by
  apply (I.quotEquivOfEq J h).injective
  simp

/-- The homomorphism `L ⧸ I →ₗ⁅R⁆ L'` induced by a homomorphism `f : L →ₗ⁅R⁆ L'` whose kernel
contains the ideal `I`. -/
def liftQ (f : L →ₗ⁅R⁆ L') (h : I ≤ f.ker) : L ⧸ I →ₗ⁅R⁆ L' where
  __ := LieSubmodule.toSubmodule I |>.liftQ (f : L →ₗ[R] L') h
  map_lie' {x y} := by
    induction x using Quotient.inductionOn with | _ x
    induction y using Quotient.inductionOn with | _ y
    exact f.map_lie x y

/-- The induced homomorphism on the quotient sends the class of `x` to `f x`. -/
@[simp]
theorem liftQ_apply (f : L →ₗ⁅R⁆ L') (h : I ≤ f.ker) (x : L) :
    I.liftQ f h (LieSubmodule.Quotient.mk x) = f x := (rfl)

/-- The linear map underlying the induced homomorphism on the quotient is `Submodule.liftQ` of
the linear map underlying `f`. -/
theorem coe_liftQ (f : L →ₗ⁅R⁆ L') (h : I ≤ f.ker) :
    ((I.liftQ f h : L ⧸ I →ₗ⁅R⁆ L') : L ⧸ I →ₗ[R] L') =
      (LieSubmodule.toSubmodule I).liftQ (f : L →ₗ[R] L')
        (((LieSubmodule.toSubmodule_le_toSubmodule I f.ker).mpr h).trans
          (LieHom.ker_toSubmodule f).le) :=
  (rfl)

/-- The homomorphism induced on the quotient is injective exactly when the ideal quotiented by
exhausts the kernel. -/
theorem liftQ_injective_iff (f : L →ₗ⁅R⁆ L') (h : I ≤ f.ker) :
    Function.Injective (I.liftQ f h) ↔ f.ker ≤ I := by
  refine ⟨fun hf x hx => I.mkQ_eq_zero.1 (hf (by simpa using hx)), fun h' => ?_⟩
  rw [← LieHom.coe_toLinearMap, ← LinearMap.ker_eq_bot, coe_liftQ]
  exact Submodule.ker_liftQ_eq_bot _ (f : L →ₗ[R] L') _ <| by
    rw [← LieHom.ker_toSubmodule, LieSubmodule.toSubmodule_le_toSubmodule]; exact h'

/-- The homomorphism induced on the quotient is surjective exactly when the original homomorphism
is. -/
@[simp]
theorem liftQ_surjective_iff (f : L →ₗ⁅R⁆ L') (h : I ≤ f.ker) :
    Function.Surjective (I.liftQ f h) ↔ Function.Surjective f := by
  rw [← LieHom.coe_toLinearMap, ← LinearMap.range_eq_top, coe_liftQ, Submodule.range_liftQ,
    LinearMap.range_eq_top, LieHom.coe_toLinearMap]

/-- The induced homomorphism on the quotient composed with the quotient map is the original
homomorphism. -/
@[simp]
theorem liftQ_mkQ (f : L →ₗ⁅R⁆ L') (h : I ≤ f.ker) : (I.liftQ f h).comp I.mkQ = f := by
  ext x
  simp

/-- Two homomorphisms out of `L ⧸ I` that agree after composition with the quotient map are
equal. -/
@[ext high]
theorem lieHom_qext {g₁ g₂ : L ⧸ I →ₗ⁅R⁆ L'} (h : ∀ x : L, g₁ (I.mkQ x) = g₂ (I.mkQ x)) :
    g₁ = g₂ := by
  apply LieHom.ext
  exact LinearMap.congr_fun <|
    Submodule.quot_hom_ext I.toSubmodule g₁.toLinearMap g₂.toLinearMap fun x => h x

/-- The factorization of `LieIdeal.liftQ` is the only one: a homomorphism out of `L ⧸ I`
restricting to `f` along the quotient map is `I.liftQ f h`. -/
theorem eq_liftQ {f : L →ₗ⁅R⁆ L'} {h : I ≤ f.ker} {g : L ⧸ I →ₗ⁅R⁆ L'}
    (hg : ∀ x : L, g (I.mkQ x) = f x) : g = I.liftQ f h :=
  I.lieHom_qext fun x => by rw [hg]; simp

/-- For ideals `J ≤ I`, the kernel of the induced map `L ⧸ J → L ⧸ I` is the image of `I` in
`L ⧸ J`. -/
theorem ker_liftQ_mkQ {J : LieIdeal R L} (h : J ≤ I.mkQ.ker) :
    (J.liftQ I.mkQ h).ker = I.map J.mkQ := by
  rw [← LieSubmodule.toSubmodule_inj, LieHom.ker_toSubmodule, coe_liftQ, Submodule.ker_liftQ,
    ← LieHom.ker_toSubmodule, mkQ_ker, coe_map_of_surjective J.surjective_mkQ]
  rfl

/-- The linear map underlying the quotient homomorphism is the quotient map of submodules. -/
theorem coe_mkQ : (I.mkQ : L →ₗ[R] L ⧸ I) = I.toSubmodule.mkQ := (rfl)

/-- The transition from the quotient by a smaller ideal to the quotient by a larger ideal. This is
the Lie algebra analogue of `Submodule.factor`. -/
def factor {I J : LieIdeal R L} (h : I ≤ J) : L ⧸ I →ₗ⁅R⁆ L ⧸ J :=
  I.liftQ J.mkQ (by rwa [mkQ_ker])

/-- A quotient transition sends each class to the class of the same representative. -/
@[simp]
theorem factor_apply {I J : LieIdeal R L} (h : I ≤ J) (x : L) :
    factor h (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk x := by
  simp [factor]

/-- A quotient transition commutes with the quotient projections. -/
@[simp]
theorem factor_mkQ {I J : LieIdeal R L} (h : I ≤ J) : (factor h).comp I.mkQ = J.mkQ :=
  I.liftQ_mkQ J.mkQ _

/-- A quotient transition at the same ideal is the identity. -/
@[simp]
theorem factor_refl : factor (le_refl I) = LieHom.id := by
  ext x
  simp [mkQ_apply]

/-- Successive quotient transitions compose to the direct transition. -/
@[simp]
theorem factor_comp {I J K : LieIdeal R L} (hIJ : I ≤ J) (hJK : J ≤ K) :
    (factor hJK).comp (factor hIJ) = factor (hIJ.trans hJK) := by
  ext x
  simp [mkQ_apply]

/-- Quotient transitions are surjective. -/
theorem factor_surjective {I J : LieIdeal R L} (h : I ≤ J) : Function.Surjective (factor h) :=
  (liftQ_surjective_iff _ _ _).2 J.surjective_mkQ

section Supplement

variable {P : LieSubalgebra R L}

/-- A Lie subalgebra `P` maps onto the quotient `L ⧸ I` exactly when it supplements the ideal
`I`, in the sense that `I + P = L`. -/
theorem mkQ_comp_incl_surjective_iff :
    Function.Surjective (I.mkQ.comp P.incl) ↔ Codisjoint I.toSubmodule P.toSubmodule := by
  -- As a function, `P → L ⧸ I` is the restriction of the quotient map of submodules to `P`.
  have hfun : ⇑(I.mkQ.comp P.incl) = I.toSubmodule.mkQ.domRestrict P.toSubmodule := by
    ext x
    simp
  rw [hfun, LinearMap.surjective_domRestrict_iff I.toSubmodule.mkQ_surjective,
    Submodule.ker_mkQ, codisjoint_comm]

/-- The kernel of the map `P → L ⧸ I` induced by a Lie subalgebra `P` is the ideal `I ∩ P` of
`P`. -/
@[simp]
theorem ker_mkQ_comp_incl : (I.mkQ.comp P.incl).ker = I.comap P.incl := by
  ext x
  rw [LieHom.mem_ker, mem_comap, LieHom.comp_apply, mkQ_apply, LieSubmodule.Quotient.mk_eq_zero']

end Supplement

section IsCompl

variable (S : LieSubalgebra R L) (h : IsCompl I.toSubmodule S.toSubmodule)

/-- A Lie subalgebra `S` complementary to a Lie ideal `I` is isomorphic to the quotient `L ⧸ I`,
the class of `x : S` corresponding to `x`. This is the Lie algebra version of
`Submodule.quotientEquivOfIsCompl`, which is its underlying linear equivalence
(`LieIdeal.toLinearEquiv_quotientEquivOfIsCompl`). -/
noncomputable def quotientEquivOfIsCompl : (L ⧸ I) ≃ₗ⁅R⁆ S :=
  (LieEquiv.ofBijective (I.mkQ.comp S.incl) <| by
    convert (Submodule.quotientEquivOfIsCompl I.toSubmodule S.toSubmodule h).symm.bijective
    ext x
    simp [mkQ_apply]).symm

/-- The inverse of `LieIdeal.quotientEquivOfIsCompl` sends `x : S` to its class. -/
@[simp]
theorem quotientEquivOfIsCompl_symm_apply (x : S) :
    (I.quotientEquivOfIsCompl S h).symm x = LieSubmodule.Quotient.mk (x : L) := by
  simp [quotientEquivOfIsCompl]

/-- `LieIdeal.quotientEquivOfIsCompl` sends the class of `x : S` to `x`. -/
@[simp]
theorem quotientEquivOfIsCompl_apply_mk_coe (x : S) :
    I.quotientEquivOfIsCompl S h (LieSubmodule.Quotient.mk (x : L)) = x := by
  rw [← quotientEquivOfIsCompl_symm_apply I S h, LieEquiv.apply_symm_apply]

/-- The linear equivalence underlying `LieIdeal.quotientEquivOfIsCompl` is
`Submodule.quotientEquivOfIsCompl`. -/
theorem toLinearEquiv_quotientEquivOfIsCompl :
    (I.quotientEquivOfIsCompl S h).toLinearEquiv =
      Submodule.quotientEquivOfIsCompl I.toSubmodule S.toSubmodule h :=
  LinearEquiv.ext fun z => by
    obtain ⟨x, rfl⟩ :=
      (Submodule.quotientEquivOfIsCompl I.toSubmodule S.toSubmodule h).symm.surjective z
    simp only [LinearEquiv.apply_symm_apply, LieEquiv.coe_toLinearEquiv]
    -- `Submodule.quotientEquivOfIsCompl` inverts to `Submodule.Quotient.mk`, of which
    -- `LieSubmodule.Quotient.mk` is an abbreviation
    exact I.quotientEquivOfIsCompl_apply_mk_coe S h x

end IsCompl

end LieIdeal

namespace LieSubmodule

variable {R K M : Type*} [CommRing R] [LieRing K] [AddCommGroup M] [Module R M]
  [LieRingModule K M] (P : LieSubmodule R K M) (N : Submodule R M) (h : IsCompl P.toSubmodule N)

/-- A submodule `N` complementary to a Lie submodule `P` is linearly equivalent to the quotient
Lie module `M ⧸ P`, the class of `x : N` corresponding to `x`. This is Mathlib's
`Submodule.quotientEquivOfIsCompl`, stated on the Lie module quotient `M ⧸ P`. For a Lie
subalgebra `H` of `L`, it applies to the `H`-module quotient `L ⧸ H.toLieSubmodule`. Unlike for
`LieIdeal.quotientEquivOfIsCompl`, the complement `N` carries no Lie structure. -/
noncomputable def quotientEquivOfIsCompl : (M ⧸ P) ≃ₗ[R] N :=
  Submodule.quotientEquivOfIsCompl P.toSubmodule N h

/-- The inverse of `LieSubmodule.quotientEquivOfIsCompl` sends `x : N` to its class. -/
@[simp]
theorem quotientEquivOfIsCompl_symm_apply (x : N) :
    (P.quotientEquivOfIsCompl N h).symm x = LieSubmodule.Quotient.mk (x : M) :=
  (rfl)

/-- `LieSubmodule.quotientEquivOfIsCompl` sends the class of `x : M` to the projection of `x`
onto `N` along `P`. -/
@[simp]
theorem quotientEquivOfIsCompl_apply_mk (x : M) :
    P.quotientEquivOfIsCompl N h (LieSubmodule.Quotient.mk x) =
      N.projectionOnto P.toSubmodule h.symm x :=
  (rfl)

/-- `LieSubmodule.quotientEquivOfIsCompl` sends the class of `x : N` to `x`. -/
theorem quotientEquivOfIsCompl_apply_mk_coe (x : N) :
    P.quotientEquivOfIsCompl N h (LieSubmodule.Quotient.mk (x : M)) = x :=
  Submodule.quotientEquivOfIsCompl_apply_mk_right h x

/-- The class of the image of `z : M ⧸ P` under `LieSubmodule.quotientEquivOfIsCompl` is `z`. -/
@[simp]
theorem mk_quotientEquivOfIsCompl_apply (z : M ⧸ P) :
    LieSubmodule.Quotient.mk (P.quotientEquivOfIsCompl N h z : M) = z :=
  (P.quotientEquivOfIsCompl N h).symm_apply_apply z

end LieSubmodule

namespace LieHom

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- **The first isomorphism theorem** for a surjective homomorphism of Lie algebras: the quotient
by its kernel is isomorphic to the target. -/
noncomputable def quotKerEquivOfSurjective (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f) :
    (L ⧸ f.ker) ≃ₗ⁅R⁆ L' :=
  LieEquiv.ofBijective (f.ker.liftQ f le_rfl)
    ⟨(f.ker.liftQ_injective_iff f le_rfl).2 le_rfl, (f.ker.liftQ_surjective_iff f le_rfl).2 hf⟩

/-- The first isomorphism theorem sends the class of `x` to `f x`. -/
@[simp]
theorem quotKerEquivOfSurjective_apply_mk (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f) (x : L) :
    f.quotKerEquivOfSurjective hf (LieSubmodule.Quotient.mk x) = f x := (rfl)

end LieHom

namespace LieSubmodule

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- Quotienting a Lie module by equal Lie submodules gives equivalent Lie modules, refining
`Submodule.quotEquivOfEq` by retaining the action of `L`. -/
def quotEquivOfEq (N N' : LieSubmodule R L M) (h : N = N') : (M ⧸ N) ≃ₗ⁅R,L⁆ M ⧸ N' where
  __ := Submodule.quotEquivOfEq N.toSubmodule N'.toSubmodule (congrArg LieSubmodule.toSubmodule h)
  map_lie' {x m} := by
    induction m using Submodule.Quotient.induction_on
    -- The underlying quotient equivalence preserves representatives definitionally.
    rfl

/-- The equivalence between quotients by equal Lie submodules preserves representatives. -/
@[simp]
theorem quotEquivOfEq_mk (N N' : LieSubmodule R L M) (h : N = N') (m : M) :
    quotEquivOfEq N N' h (LieSubmodule.Quotient.mk (N := N) m) = LieSubmodule.Quotient.mk m :=
  Submodule.quotEquivOfEq_mk _ _ (congrArg LieSubmodule.toSubmodule h) m

end LieSubmodule

namespace LieModuleHom

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- **The first isomorphism theorem** for a surjective homomorphism of Lie modules: the quotient
by its kernel is isomorphic to the target. -/
noncomputable def quotKerEquivOfSurjective (f : M →ₗ⁅R,L⁆ N) (hf : Function.Surjective f) :
    (M ⧸ f.ker) ≃ₗ⁅R,L⁆ N :=
  { (f : M →ₗ[R] N).quotKerEquivOfSurjective hf with
    map_lie' {x m} := by
      induction m using Submodule.Quotient.induction_on with | H m => ?_
      -- The action of `x` on the class of `m` is the class of `⁅x, m⁆`, and the underlying linear
      -- equivalence sends the class of `m` to `f m`; both hold definitionally.
      exact f.map_lie x m }

/-- The first isomorphism theorem for Lie modules sends the class of `m` to `f m`. -/
@[simp]
theorem quotKerEquivOfSurjective_apply_mk (f : M →ₗ⁅R,L⁆ N) (hf : Function.Surjective f)
    (m : M) : f.quotKerEquivOfSurjective hf (LieSubmodule.Quotient.mk m) = f m := (rfl)

/-- The inverse of the first isomorphism theorem for Lie modules sends `f m` to the class of `m`. -/
@[simp]
theorem quotKerEquivOfSurjective_symm_apply (f : M →ₗ⁅R,L⁆ N) (hf : Function.Surjective f)
    (m : M) : (f.quotKerEquivOfSurjective hf).symm (f m) = LieSubmodule.Quotient.mk m :=
  (LieModuleEquiv.symm_apply_eq _).mpr (quotKerEquivOfSurjective_apply_mk f hf m).symm

end LieModuleHom

namespace TauCeti

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- The inverse of the first isomorphism theorem sends `f x` to the class of `x`. -/
@[simp]
theorem _root_.LieHom.quotKerEquivOfSurjective_symm_apply (f : L →ₗ⁅R⁆ L')
    (hf : Function.Surjective f) (x : L) :
    (f.quotKerEquivOfSurjective hf).symm (f x) = LieSubmodule.Quotient.mk x := by
  simpa only [LieHom.quotKerEquivOfSurjective_apply_mk] using
    (f.quotKerEquivOfSurjective hf).symm_apply_apply (LieSubmodule.Quotient.mk x)

variable (I : LieIdeal R L) {P : LieSubalgebra R L}

/-- **A complement inside a supplement.** If a Lie subalgebra `P` supplements an ideal `I`, then a
complement in `P` of the ideal `I ∩ P` of `P` is a complement of `I` in `L`. -/
theorem _root_.LieIdeal.isCompl_map_incl (hIP : Codisjoint I.toSubmodule P.toSubmodule)
    {J : LieSubalgebra R P} (hJ : IsCompl (I.comap P.incl).toSubmodule J.toSubmodule) :
    IsCompl I.toSubmodule (J.map P.incl).toSubmodule := by
  refine ⟨Submodule.disjoint_def.2 fun x hxI hxJ ↦ ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x ↦ ?_)⟩
  · obtain ⟨j, hj, rfl⟩ := (LieSubalgebra.mem_map ..).1 hxJ
    rw [Submodule.disjoint_def.1 hJ.disjoint j (LieIdeal.mem_comap.2 hxI) hj, map_zero]
  · obtain ⟨i, hi, s, hs, rfl⟩ := Submodule.mem_sup.1 (hIP.eq_top ▸ Submodule.mem_top (x := x))
    obtain ⟨k, hk, j, hj, hkj⟩ := Submodule.mem_sup.1
      (hJ.codisjoint.eq_top ▸ Submodule.mem_top (x := (⟨s, hs⟩ : P)))
    refine Submodule.mem_sup.2 ⟨i + P.incl k, I.add_mem hi (LieIdeal.mem_comap.1 hk), P.incl j,
      (LieSubalgebra.mem_map ..).2 ⟨j, hj, rfl⟩, ?_⟩
    rw [add_assoc, ← map_add, hkj, LieSubalgebra.coe_incl]

end TauCeti

/-! ## Maps between quotients and central kernels -/

namespace LieIdeal

variable {R L L' L'' : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [LieRing L''] [LieAlgebra R L'']

variable (I : LieIdeal R L) (J : LieIdeal R L')

/-- The Lie homomorphism induced on quotients by a map carrying `I` into `J`. -/
def mapQ (f : L →ₗ⁅R⁆ L') (h : I ≤ J.comap f) : L ⧸ I →ₗ⁅R⁆ L' ⧸ J :=
  I.liftQ (J.mkQ.comp f) (by
    intro x hx
    rw [LieHom.mem_ker, LieHom.comp_apply, mkQ_apply,
      LieSubmodule.Quotient.mk_eq_zero']
    exact h hx)

/-- The underlying linear map is Mathlib's map between module quotients. -/
theorem toLinearMap_mapQ (f : L →ₗ⁅R⁆ L') (h : I ≤ J.comap f) :
    (I.mapQ J f h).toLinearMap =
      I.toSubmodule.mapQ J.toSubmodule f.toLinearMap (by intro x hx; exact h hx) := by
  rw [mapQ, coe_liftQ]
  rfl

/-- The induced map sends the class of `x` to the class of `f x`. -/
@[simp]
theorem mapQ_apply (f : L →ₗ⁅R⁆ L') (h : I ≤ J.comap f) (x : L) :
    I.mapQ J f h (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk (f x) := by
  simp [mapQ, LieHom.comp_apply]

/-- The square formed by the two quotient projections commutes. -/
@[simp]
theorem mapQ_mkQ (f : L →ₗ⁅R⁆ L') (h : I ≤ J.comap f) :
    (I.mapQ J f h).comp I.mkQ = J.mkQ.comp f :=
  I.liftQ_mkQ (J.mkQ.comp f) _

/-- The identity induces the identity on a Lie quotient. -/
@[simp]
theorem mapQ_id (h : I ≤ I.comap (LieHom.id : L →ₗ⁅R⁆ L) := le_rfl) :
    I.mapQ I LieHom.id h = LieHom.id := by
  apply I.lieHom_qext
  intro x
  simp [mkQ_apply]

/-- Passing to quotients respects composition of Lie homomorphisms. -/
theorem mapQ_comp (K : LieIdeal R L'') (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'')
    (hf : I ≤ J.comap f) (hg : J ≤ K.comap g)
    (hgf : I ≤ K.comap (g.comp f) := fun _ hx => hg (hf hx)) :
    I.mapQ K (g.comp f) hgf = (J.mapQ K g hg).comp (I.mapQ J f hf) := by
  apply I.lieHom_qext
  intro x
  simp [mkQ_apply]

/-- A map between quotients making the quotient square commute exists exactly
when the original map carries the source ideal into the target ideal. -/
theorem exists_mapQ_iff (f : L →ₗ⁅R⁆ L') :
    (∃ g : L ⧸ I →ₗ⁅R⁆ L' ⧸ J, g.comp I.mkQ = J.mkQ.comp f) ↔
      I ≤ J.comap f := by
  constructor
  · rintro ⟨g, hg⟩ x hx
    have hzero : I.mkQ x = 0 := by
      simpa only [mkQ_apply, LieSubmodule.Quotient.mk_eq_zero'] using hx
    have heq : (J.mkQ.comp f) x = 0 := by
      rw [← hg, LieHom.comp_apply, hzero, map_zero]
    rw [LieHom.comp_apply, mkQ_apply, LieSubmodule.Quotient.mk_eq_zero'] at heq
    exact mem_comap.mpr heq
  · intro h
    exact ⟨I.mapQ J f h, I.mapQ_mkQ J f h⟩

/-- The kernel on quotients is the image of the inverse image of the target ideal. -/
theorem ker_mapQ (f : L →ₗ⁅R⁆ L') (h : I ≤ J.comap f) :
    (I.mapQ J f h).ker = (J.comap f).map I.mkQ := by
  rw [← LieSubmodule.toSubmodule_inj, LieHom.ker_toSubmodule,
    toLinearMap_mapQ, Submodule.ker_mapQ,
    coe_map_of_surjective I.surjective_mkQ]
  rfl

/-- The induced quotient map is injective exactly when the inverse image of the
target ideal contains no additional elements. -/
theorem mapQ_injective_iff (f : L →ₗ⁅R⁆ L') (h : I ≤ J.comap f) :
    Function.Injective (I.mapQ J f h) ↔ J.comap f ≤ I := by
  rw [← LieHom.ker_eq_bot, ker_mapQ, LieIdeal.map_eq_bot_iff, mkQ_ker]

/-- Surjectivity of the original map implies surjectivity on quotients. -/
theorem mapQ_surjective (f : L →ₗ⁅R⁆ L') (h : I ≤ J.comap f)
    (hf : Function.Surjective f) : Function.Surjective (I.mapQ J f h) :=
  (I.liftQ_surjective_iff _ _).2 (J.surjective_mkQ.comp hf)

section Nested

variable (I J : LieIdeal R L)

/-- The identity induces the transition between nested quotient ideals. -/
theorem mapQ_id_eq_factor (h : I ≤ J) :
    I.mapQ J LieHom.id (fun _ hx => h hx) = factor h := by
  apply I.lieHom_qext
  intro x
  exact (I.mapQ_apply J LieHom.id h x).trans (factor_apply h x).symm

variable {I J} in
/-- For ideals `I ≤ I'` and `J ≤ J'`, the inclusion of `I` into `I'` carries `J ∩ I` into `J' ∩ I'`.
So it induces a homomorphism `I ⧸ (J ∩ I) → I' ⧸ (J' ∩ I')`, by `LieIdeal.mapQ`. -/
theorem comap_incl_le_comap_inclusion {I' J' : LieIdeal R L} (hI : I ≤ I') (hJ : J ≤ J') :
    J.comap I.incl ≤ (J'.comap I'.incl).comap (inclusion hI) := fun x hx => by
  rw [mem_comap, incl_apply] at hx
  rw [mem_comap, mem_comap, incl_apply, coe_inclusion]
  exact hJ hx

/-- An ideal has central image in the quotient by `I` exactly when all its
brackets with the ambient algebra belong to `I`. -/
theorem map_mkQ_le_center_iff :
    J.map I.mkQ ≤ LieAlgebra.center R (L ⧸ I) ↔ ⁅(⊤ : LieIdeal R L), J⁆ ≤ I := by
  rw [LieModule.le_max_triv_iff_bracket_eq_bot]
  have htop : (⊤ : LieIdeal R L).map I.mkQ = ⊤ := by
    rw [← LieHom.idealRange_eq_map,
      I.mkQ.idealRange_eq_top_of_surjective I.surjective_mkQ]
  rw [← htop, ← LieIdeal.map_bracket_eq _ I.surjective_mkQ,
    LieIdeal.map_eq_bot_iff, mkQ_ker]

/-- A quotient transition is a central extension exactly when bracketing with
the larger ideal lands in the smaller ideal. -/
theorem ker_factor_le_center_iff (h : I ≤ J) :
    (factor h).ker ≤ LieAlgebra.center R (L ⧸ I) ↔
      ⁅(⊤ : LieIdeal R L), J⁆ ≤ I := by
  rw [factor, J.ker_liftQ_mkQ]
  exact I.map_mkQ_le_center_iff J

end Nested

/-- Induced maps commute with the transitions obtained by enlarging the source
and target ideals. -/
theorem factor_comp_mapQ (I' : LieIdeal R L) (J' : LieIdeal R L')
    (hI : I ≤ I') (hJ : J ≤ J') (f : L →ₗ⁅R⁆ L')
    (hf : I ≤ J.comap f) (hf' : I' ≤ J'.comap f) :
    (factor hJ).comp (I.mapQ J f hf) =
      (I'.mapQ J' f hf').comp (factor hI) := by
  apply I.lieHom_qext
  intro x
  simp [mkQ_apply]

end LieIdeal

namespace LieSubmodule.Quotient

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] (N : LieSubmodule R L M)

/-- The linear map underlying the quotient map of a Lie module is the quotient map of
submodules. -/
theorem coe_mk' : (mk' N : M →ₗ[R] M ⧸ N) = N.toSubmodule.mkQ := (rfl)

/-- The preimage in `M` of the image of a Lie submodule `N'` in `M ⧸ N` is `N ⊔ N'`; in
particular, a Lie submodule containing `N` is the preimage of its image. -/
@[simp]
theorem comap_map_mk' (N' : LieSubmodule R L M) : (N'.map (mk' N)).comap (mk' N) = N ⊔ N' :=
  LieSubmodule.toSubmodule_injective <| by
    rw [LieSubmodule.toSubmodule_comap, LieSubmodule.toSubmodule_map, coe_mk',
      LieSubmodule.sup_toSubmodule]
    exact Submodule.comap_map_mkQ N.toSubmodule N'.toSubmodule

end LieSubmodule.Quotient

namespace LieEquiv

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂]
  [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) {H : LieSubalgebra R L₁} {K : LieSubalgebra R L₂}

open LieSubmodule.Quotient in
/-- Let a Lie algebra equivalence `e : L₁ ≃ₗ⁅R⁆ L₂` map the Lie subalgebra `H` onto `K`. Then the
trace of `x : H` on `L₁ / H` is the trace of `e x` on `L₂ / K`. -/
theorem trace_toEnd_quotient_ofSubalgebras (h : H.map e = K) (x : H) :
    LinearMap.trace R _
        (LieModule.toEnd R K (L₂ ⧸ K.toLieSubmodule) (e.ofSubalgebras H K h x)) =
      LinearMap.trace R _ (LieModule.toEnd R H (L₁ ⧸ H.toLieSubmodule) x) := by
  have hHK : H.toSubmodule.map (e.toLinearEquiv : L₁ →ₗ[R] L₂) = K.toSubmodule := by
    rw [← h, LieSubalgebra.map_toSubmodule]
    -- The linear maps underlying `e` as a linear equivalence and as a homomorphism agree by `rfl`.
    rfl
  let q : (L₁ ⧸ H.toLieSubmodule) ≃ₗ[R] L₂ ⧸ K.toLieSubmodule :=
    Submodule.Quotient.equiv _ _ e.toLinearEquiv hHK
  -- A quotient by a Lie submodule is by definition the quotient by the underlying submodule, but
  -- the two carry different `HasQuotient` instances, which `mapQ_apply` has to unfold.
  have hq (y : L₁) : q (mk' H.toLieSubmodule y) = mk' K.toLieSubmodule (e y) :=
    Submodule.mapQ_apply _ _ _ (h := Submodule.map_le_iff_le_comap.mp hHK.le) y
  rw [← LinearMap.trace_conj' _ q, LinearEquiv.conj_apply]
  refine congrArg _ ((LinearEquiv.eq_comp_toLinearMap_symm ..).mpr (LinearMap.ext fun z ↦ ?_))
  obtain ⟨y, rfl⟩ := surjective_mk' _ z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieModule.toEnd_apply_apply, hq,
    ← LieModuleHom.map_lie, LieSubalgebra.coe_bracket_of_module, LieEquiv.ofSubalgebras_apply,
    LieEquiv.map_lie]

end LieEquiv

/-- Let a group act on a Lie algebra `L` by automorphisms that preserve a Lie subalgebra `P`. Then
the trace of the action of `P` on `L / P` is invariant under the group. -/
theorem LieSubalgebra.trace_toEnd_quotient_representation_apply {R L Γ : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [Group Γ] {ρ : Representation R Γ L}
    [ρ.IsLieAction] {P : LieSubalgebra R L}
    (hP : ∀ γ, ∀ x ∈ P, ρ γ x ∈ P) (γ : Γ) (x : P) :
    LinearMap.trace R _
        (LieModule.toEnd R P (L ⧸ P.toLieSubmodule) ⟨ρ γ x, hP γ x x.property⟩) =
      LinearMap.trace R _ (LieModule.toEnd R P (L ⧸ P.toLieSubmodule) x) := by
  have hγ : Function.Bijective (ρ.toLieHom γ) := by
    simpa only [funext (ρ.toLieHom_apply γ)] using ρ.apply_bijective γ
  let e : L ≃ₗ⁅R⁆ L := LieEquiv.ofBijective (ρ.toLieHom γ) hγ
  have he (v : L) : e v = ρ γ v := by rw [LieEquiv.ofBijective_apply, ρ.toLieHom_apply]
  have heP : P.map e = P := map_eq_of_mem e (fun x hx ↦ he x ▸ hP γ x hx) fun y hy ↦ by
    have : e.symm y = ρ γ⁻¹ y := by rw [e.symm_apply_eq, he, Representation.self_inv_apply]
    exact this ▸ hP γ⁻¹ y hy
  have hex : e.ofSubalgebras P P heP x = ⟨ρ γ x, hP γ x x.property⟩ :=
    Subtype.ext ((LieEquiv.ofSubalgebras_apply ..).trans (he x))
  rw [← e.trace_toEnd_quotient_ofSubalgebras heP x, hex]
