/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Polynomial evaluation modules

`Module.AEval'.map` turns an intertwiner into a polynomial-linear map.

`Module.AEval.conj_aeval_eq_lsmul` transports the action of a polynomial evaluation to
scalar multiplication on the associated polynomial module using `Module.AEval.of_aeval_smul`.
Hence the kernel of `q(g)`, for an endomorphism `g`, has the same `finrank` over `R` as the
`q`-torsion of any `R[X]`-module isomorphic to `Module.AEval' g`
(`Module.End.finrank_ker_aeval_eq_finrank_torsionBy`).
`LinearEquiv.ofAEval_of` evaluates Mathlib's equivalences `LinearEquiv.ofAEval` out of a polynomial
module.

An endomorphism `f` of an `R`-module `M` makes `M` an `R[X]`-module `Module.AEval' f`, on which
`X` acts by `f`. The `R[X]`-linear isomorphisms `AEval' f ≃ AEval' g` are exactly the `R`-linear
isomorphisms `e : M ≃ N` intertwining `f` and `g`, that is with `e ∘ f = g ∘ e`
(`Module.AEval'.linearEquivEquivIntertwining`). In particular `AEval' f` and `AEval' g` are
isomorphic exactly when some isomorphism intertwines `f` and `g`
(`Module.AEval'.nonempty_linearEquiv_iff`), and the automorphisms of `AEval' f` are the
automorphisms of `M` commuting with `f`. In terms of the conjugation action of the units of
`Module.End R M`, the automorphism group of `AEval' f` is the stabilizer of `f`
(`Module.AEval'.stabilizerMulEquiv`), and `f` and `g` are conjugate exactly when `AEval' f` and
`AEval' g` are isomorphic (`Module.AEval'.orbitRel_iff_nonempty_linearEquiv`). So the isomorphism
classes of the modules `AEval' f` and their automorphism groups are the orbits and stabilizers of
this action. For a finite-dimensional vector space `M` and a nilpotent
`f`, `AEval' f` is a module of finite length over `R[X]` killed by a power of `X`; this is how
torsion modules over a power series ring `κ⟦t⟧` are described by nilpotent endomorphisms.

An `R`-linear map from an `R[X]`-module into `M` turning multiplication by `X` into `f` is
`R[X]`-linear as a map into `AEval' f` (`LinearMap.toAEval'`).

For a componentwise product `f.prodMap g`, the module `AEval' (f.prodMap g)` is the product of
`AEval' f` and `AEval' g` (`Module.AEval'.prodMapEquiv`).

If `P(φ) = 0` for a polynomial `P`, then `AEval' φ` is killed by `P`
(`Module.AEval'.isTorsionBy_of_aeval_eq_zero`), so it is a module over `AdjoinRoot P = R[X]/(P)`
(`Module.AEval'.adjoinRootModule`), compatibly with the action of `R`
(`Module.AEval'.isScalarTower_adjoinRoot`). The class of a polynomial `p` acts as `p`
(`Module.AEval'.mk_smul`), and in particular the root of `P` acts by `φ`
(`Module.AEval'.root_smul_of`). For `P` irreducible over a field `R`, this makes `M` a vector space
over the field `R[X]/(P)` on which `φ` is multiplication by a scalar, which is how an endomorphism
killed by an irreducible polynomial is brought to a normal form.

## Provenance

* The `AdjoinRoot P`-module structure on `AEval' φ` is the construction used in
  `Module.End.exists_conj_lmul_eq_of_aeval_eq_zero`, adapted from grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/LocalGL/Green/CuspidalFunctions.lean` (`New.exists_conj_mulLeft_eq`).
-/

public section

open Module Polynomial

namespace Module.AEval'

section Map

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] {N : Module.End R V} {N' : Module.End R W}

/-- A linear map intertwining two endomorphisms induces a polynomial-linear map. -/
noncomputable def map (f : V →ₗ[R] W) (hf : ∀ v, f (N v) = N' (f v)) :
    AEval' N →ₗ[R[X]] AEval' N' :=
  LinearMap.ofAEval N ((AEval'.of N').toLinearMap ∘ₗ f) fun v =>
    (congrArg (AEval'.of N') (hf v)).trans (AEval'.X_smul_of N' (f v)).symm

/-- In the underlying modules the induced map is the given intertwiner. -/
theorem map_apply (f : V →ₗ[R] W) (hf : ∀ v, f (N v) = N' (f v)) (x : AEval' N) :
    map f hf x = AEval'.of N' (f ((AEval'.of N).symm x)) := (rfl)

/-- The induced map acts on vectors by the original intertwiner. -/
@[simp]
theorem map_of (f : V →ₗ[R] W) (hf : ∀ v, f (N v) = N' (f v)) (v : V) :
    map f hf (AEval'.of N v) = AEval'.of N' (f v) := by
  rw [map_apply, LinearEquiv.symm_apply_apply]

theorem map_injective {f : V →ₗ[R] W} (hf : ∀ v, f (N v) = N' (f v))
    (h : Function.Injective f) : Function.Injective (map f hf) := by
  intro x y he
  rw [map_apply, map_apply] at he
  exact (AEval'.of N).symm.injective (h ((AEval'.of N').injective he))

theorem map_surjective {f : V →ₗ[R] W} (hf : ∀ v, f (N v) = N' (f v))
    (h : Function.Surjective f) : Function.Surjective (map f hf) := by
  intro y
  obtain ⟨w, rfl⟩ := (AEval'.of N').surjective y
  obtain ⟨v, rfl⟩ := h w
  exact ⟨AEval'.of N v, map_of f hf v⟩

@[simp] theorem map_id (N : Module.End R V) :
    map (LinearMap.id : V →ₗ[R] V) (N := N) (N' := N) (fun _ ↦ rfl) = LinearMap.id := by
  ext x
  obtain ⟨v, rfl⟩ := (AEval'.of N).surjective x
  rw [map_of, LinearMap.id_apply, LinearMap.id_apply]

variable {U : Type*} [AddCommMonoid U] [Module R U] {N'' : Module.End R U}

/-- Composition of intertwiners induces composition of polynomial-linear maps. -/
theorem map_comp (g : W →ₗ[R] U) (hg : ∀ w, g (N' w) = N'' (g w))
    (f : V →ₗ[R] W) (hf : ∀ v, f (N v) = N' (f v)) :
    map (g ∘ₗ f) (N := N) (N' := N'') (fun v ↦ (congrArg g (hf v)).trans (hg _)) =
      map g hg ∘ₗ map f hf := by
  ext x
  obtain ⟨v, rfl⟩ := (AEval'.of N).surjective x
  rw [map_of, LinearMap.comp_apply, LinearMap.comp_apply, map_of, map_of]

/-- An exact pair of intertwiners stays exact over the polynomial ring. -/
theorem map_exact {f : V →ₗ[R] W} {g : W →ₗ[R] U}
    (hf : ∀ v, f (N v) = N' (f v)) (hg : ∀ w, g (N' w) = N'' (g w))
    (h : Function.Exact f g) : Function.Exact (map f hf) (map g hg) := by
  intro y
  obtain ⟨w, rfl⟩ := (AEval'.of N').surjective y
  constructor
  · intro hw
    rw [map_of, map_eq_zero_iff _ (AEval'.of N'').injective] at hw
    obtain ⟨v, rfl⟩ := (h w).mp hw
    exact ⟨AEval'.of N v, map_of f hf v⟩
  · rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := (AEval'.of N).surjective x
    rw [← hx, map_of, map_of, (h (f v)).mpr ⟨v, rfl⟩, map_zero]

end Map

end Module.AEval'

namespace Module.AEval

/-- Transporting the action of `aeval a p` along `AEval.of R M a` gives scalar multiplication
by `p` on `AEval R M a`. -/
@[simp]
theorem conj_aeval_eq_lsmul {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (a : A) (p : R[X]) :
    (AEval.of R M a).conj (Algebra.lsmul R R M (aeval a p)) =
      Algebra.lsmul R R (AEval R M a) p := by
  ext x
  rw [LinearEquiv.conj_apply_apply, Algebra.lsmul_coe, Algebra.lsmul_coe,
    AEval.of_aeval_smul, LinearEquiv.apply_symm_apply]

/-- The `R[X]`-linear equivalence `LinearEquiv.ofAEval a f hf` out of `AEval R M a` applies `f`. -/
@[simp]
theorem _root_.LinearEquiv.ofAEval_of {R A M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [AddCommMonoid N]
    [Module R N] [Module R[X] N] [IsScalarTower R R[X] N] {a : A} (f : M ≃ₗ[R] N)
    (hf : ∀ m : M, f (a • m) = (X : R[X]) • f m) (m : M) :
    LinearEquiv.ofAEval a f hf (AEval.of R M a m) = f m := by
  simp [LinearEquiv.ofAEval, LinearMap.ofAEval]

/-- Polynomial scalars act on the evaluation module through their values. -/
@[simp] theorem smul_eq_eval_smul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {r : R} (p : R[X]) (x : AEval R V r) : p • x = p.eval r • x := by
  apply (of R V r).symm.injective
  rw [of_symm_smul, coe_aeval_eq_eval, map_smul]

end Module.AEval

/-- If `V`, as an `R[X]`-module through its endomorphism `g`, is isomorphic to `M`, then the kernel
of `q(g)` has the same `finrank` over `R` as the `q`-torsion of `M`. -/
theorem Module.End.finrank_ker_aeval_eq_finrank_torsionBy {R V M : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] {g : End R V} (φ : AEval' g ≃ₗ[R[X]] M) (q : R[X]) :
    finrank R (LinearMap.ker (aeval g q)) = finrank R (Submodule.torsionBy R[X] M q) := by
  let E : V ≃ₗ[R] M := AEval'.of g ≪≫ₗ φ.restrictScalars R
  have hE (x : V) : q • E x = E (aeval g q x) := by
    simp only [E, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← map_smul, ← AEval.of_aeval_smul, Module.End.smul_def]
  have h : (LinearMap.ker (aeval g q)).map E.toLinearMap =
      (Submodule.torsionBy R[X] M q).restrictScalars R := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    simp [hE]
  rw [(E.submoduleMap _).finrank_eq, h]
  exact ((Submodule.restrictScalarsEquiv R R[X] M _).restrictScalars R).finrank_eq

namespace Module.AEval'

section ToAEval'

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]

/-- **Maps into a polynomial evaluation module.** An `R`-linear map `g` from an `R[X]`-module `N`
to `M` which turns multiplication by `X` into `f` is `R[X]`-linear as a map into `AEval' f`. This
is the counterpart of Mathlib's `LinearMap.ofAEval` for maps into `AEval' f`. -/
def _root_.LinearMap.toAEval' (g : N →ₗ[R] M) {f : Module.End R M}
    (hg : ∀ n, g ((X : R[X]) • n) = f (g n)) : N →ₗ[R[X]] AEval' f where
  toFun n := AEval'.of f (g n)
  map_add' n n' := by rw [map_add, map_add]
  map_smul' p n := by
    rw [RingHom.id_apply]
    induction p using Polynomial.induction_on generalizing n with
    | C a => rw [AEval.C_smul, ← map_smul, ← map_smul, C_eq_algebraMap, algebraMap_smul]
    | add p q hp hq => rw [add_smul, map_add, map_add, hp, hq, add_smul]
    | monomial i a h =>
      rw [pow_succ, ← mul_assoc, mul_smul _ X, mul_smul _ X, h, AEval'.X_smul_of, hg]

/-- `LinearMap.toAEval'` applies `g` and reads the result in `AEval' f`. -/
@[simp]
theorem _root_.LinearMap.toAEval'_apply (g : N →ₗ[R] M) {f : Module.End R M}
    (hg : ∀ n, g ((X : R[X]) • n) = f (g n)) (n : N) : g.toAEval' hg n = AEval'.of f (g n) :=
  (rfl)

end ToAEval'

section ProdMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (f : Module.End R M) (g : Module.End R N)

/-- **The polynomial evaluation module of a componentwise product** `f.prodMap g` is the product of
those of `f` and `g`. -/
noncomputable def prodMapEquiv : AEval' (f.prodMap g) ≃ₗ[R[X]] AEval' f × AEval' g :=
  LinearEquiv.ofAEval _ ((AEval'.of f).prodCongr (AEval'.of g)) fun p ↦ by
    ext <;> simp [AEval'.X_smul_of]

/-- `Module.AEval'.prodMapEquiv` is the identity of `M × N` on underlying vectors. -/
@[simp]
theorem prodMapEquiv_of (p : M × N) :
    prodMapEquiv f g (AEval'.of (f.prodMap g) p) = (AEval'.of f p.1, AEval'.of g p.2) := by
  simp [prodMapEquiv]

/-- The inverse of `Module.AEval'.prodMapEquiv` is the identity of `M × N` on underlying
vectors. -/
@[simp]
theorem prodMapEquiv_symm_of (m : M) (n : N) :
    (prodMapEquiv f g).symm (AEval'.of f m, AEval'.of g n) = AEval'.of (f.prodMap g) (m, n) := by
  rw [LinearEquiv.symm_apply_eq, prodMapEquiv_of]

end ProdMap

section AdjoinRoot

/-- If `P(φ) = 0`, then `P` kills the `R[X]`-module `Module.AEval' φ`. -/
theorem isTorsionBy_of_aeval_eq_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {φ : Module.End R M} {P : R[X]} (h : aeval φ P = 0) :
    IsTorsionBy R[X] (AEval' φ) P :=
  Module.mem_annihilator.1 <| (AEval.annihilator_eq_ker_aeval φ).ge h

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {φ : Module.End R M}
  {P : R[X]}

/-- If `P(φ) = 0`, then `Module.AEval' φ` is a module over `AdjoinRoot P`, which is the quotient
`R[X] ⧸ Ideal.span {P}`. This is not an instance, because the hypothesis `P(φ) = 0` cannot be
inferred. -/
noncomputable abbrev adjoinRootModule (h : aeval φ P = 0) : Module (AdjoinRoot P) (AEval' φ) :=
  (isTorsionBy_of_aeval_eq_zero h).module

/-- The action of `R[X]/(P)` on `Module.AEval' φ` is compatible with that of `R`. -/
theorem isScalarTower_adjoinRoot (h : aeval φ P = 0) :
    letI := adjoinRootModule h
    IsScalarTower R (AdjoinRoot P) (AEval' φ) :=
  IsTorsionBySet.isScalarTower _

/-- The class of `p` in `R[X]/(P)` acts on `Module.AEval' φ` as `p`. -/
@[simp]
theorem mk_smul (h : aeval φ P = 0) (p : R[X]) (x : AEval' φ) :
    letI := adjoinRootModule h
    AdjoinRoot.mk P p • x = p • x :=
  -- `AdjoinRoot.mk P` is by definition the quotient map `Ideal.Quotient.mk (Ideal.span {P})`.
  (isTorsionBy_of_aeval_eq_zero h).mk_smul p x

/-- The root of `P` in `R[X]/(P)` acts on `Module.AEval' φ` by `φ`. -/
@[simp]
theorem root_smul_of (h : aeval φ P = 0) (m : M) :
    letI := adjoinRootModule h
    AdjoinRoot.root P • AEval'.of φ m = AEval'.of φ (φ m) := by
  rw [← AdjoinRoot.mk_X, mk_smul, AEval'.X_smul_of]

end AdjoinRoot

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (f : Module.End R M) (g : Module.End R N)

/-- **Isomorphisms of polynomial evaluation modules are intertwining isomorphisms.** The
`R[X]`-linear isomorphisms `AEval' f ≃ AEval' g` correspond to the `R`-linear isomorphisms
`e : M ≃ N` with `e (f m) = g (e m)` for all `m`, by reading an isomorphism through
`AEval'.of f` and `AEval'.of g`. -/
noncomputable def linearEquivEquivIntertwining :
    (AEval' f ≃ₗ[R[X]] AEval' g) ≃ {e : M ≃ₗ[R] N // ∀ m, e (f m) = g (e m)} where
  toFun Φ := ⟨(AEval'.of f).trans ((Φ.restrictScalars R).trans (AEval'.of g).symm), fun m ↦ by
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← AEval'.of_symm_X_smul, ← map_smul, AEval'.X_smul_of]⟩
  invFun e := LinearEquiv.ofAEval f (e.val.trans (AEval'.of g)) fun m ↦ by
    simp [Module.End.smul_def, e.property, AEval'.X_smul_of]
  left_inv Φ := by ext; simp [LinearEquiv.ofAEval, LinearMap.ofAEval]
  right_inv e := by ext; simp [LinearEquiv.ofAEval, LinearMap.ofAEval]

@[simp]
theorem coe_linearEquivEquivIntertwining_apply (Φ : AEval' f ≃ₗ[R[X]] AEval' g) (m : M) :
    (linearEquivEquivIntertwining f g Φ : M ≃ₗ[R] N) m = (AEval'.of g).symm (Φ (AEval'.of f m)) :=
  (rfl)

@[simp]
theorem linearEquivEquivIntertwining_symm_apply_of
    (e : {e : M ≃ₗ[R] N // ∀ m, e (f m) = g (e m)}) (m : M) :
    (linearEquivEquivIntertwining f g).symm e (AEval'.of f m) = AEval'.of g (e.val m) := by
  simp [linearEquivEquivIntertwining, LinearEquiv.ofAEval, LinearMap.ofAEval]

variable {f g} in
/-- **Isomorphic polynomial evaluation modules.** `AEval' f` and `AEval' g` are isomorphic as
`R[X]`-modules exactly when some `R`-linear isomorphism `e : M ≃ N` intertwines `f` and `g`. -/
theorem nonempty_linearEquiv_iff :
    Nonempty (AEval' f ≃ₗ[R[X]] AEval' g) ↔ ∃ e : M ≃ₗ[R] N, ∀ m, e (f m) = g (e m) :=
  (linearEquivEquivIntertwining f g).nonempty_congr.trans nonempty_subtype

open MulAction ConjAct LinearMap.GeneralLinearGroup in
/-- **The automorphism group of a polynomial evaluation module** is the centralizer of `f` among
the units of `Module.End R M`: the stabilizer of `f` under conjugation is isomorphic to the group
of `R[X]`-linear automorphisms of `AEval' f`, a unit `u` acting by `u` on `M`. -/
noncomputable def stabilizerMulEquiv :
    stabilizer (ConjAct (Module.End R M)ˣ) f ≃* (AEval' f ≃ₗ[R[X]] AEval' f) where
  toFun u := (linearEquivEquivIntertwining f f).symm ⟨toLinearEquiv (ofConjAct u.val), fun m ↦
    LinearMap.congr_fun ((units_smul_eq_self_iff _ f).1 (mem_stabilizer_iff.1 u.property)).eq m⟩
  invFun Φ := ⟨toConjAct (ofLinearEquiv (linearEquivEquivIntertwining f f Φ).val), by
    rw [mem_stabilizer_iff, units_smul_eq_self_iff, ofConjAct_toConjAct]
    exact LinearMap.ext (linearEquivEquivIntertwining f f Φ).property⟩
  left_inv u := Subtype.ext <| ofConjAct.injective <| Units.ext <| LinearMap.ext fun m ↦ by
    simp [ofLinearEquiv, toLinearEquiv]
  right_inv Φ := by
    ext x
    obtain ⟨m, rfl⟩ := (AEval'.of f).surjective x
    simp [ofLinearEquiv, toLinearEquiv]
  map_mul' u v := by
    ext x
    obtain ⟨m, rfl⟩ := (AEval'.of f).surjective x
    simp [toLinearEquiv]

open MulAction ConjAct in
@[simp]
theorem stabilizerMulEquiv_apply_of (u : stabilizer (ConjAct (Module.End R M)ˣ) f) (m : M) :
    stabilizerMulEquiv f u (AEval'.of f m) =
      AEval'.of f (((ofConjAct u.val : (Module.End R M)ˣ) : Module.End R M) m) := by
  simp [stabilizerMulEquiv, LinearMap.GeneralLinearGroup.toLinearEquiv]

open MulAction ConjAct LinearMap.GeneralLinearGroup in
/-- **Conjugate endomorphisms give isomorphic polynomial evaluation modules.** Two endomorphisms
`f` and `g` of `M` are conjugate under the units of `Module.End R M` exactly when `AEval' f` and
`AEval' g` are isomorphic `R[X]`-modules. -/
theorem orbitRel_iff_nonempty_linearEquiv {f g : Module.End R M} :
    orbitRel (ConjAct (Module.End R M)ˣ) (Module.End R M) f g ↔
      Nonempty (AEval' f ≃ₗ[R[X]] AEval' g) := by
  rw [orbitRel_apply, mem_orbit_iff, nonempty_linearEquiv_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨toLinearEquiv (ofConjAct u)⁻¹, fun m ↦ ?_⟩
    have h : (((ofConjAct u)⁻¹ : (Module.End R M)ˣ) : Module.End R M) * (u • g) =
        g * ((ofConjAct u)⁻¹ : (Module.End R M)ˣ) := by
      rw [units_smul_def, mul_assoc, Units.inv_mul_cancel_left]
    exact LinearMap.congr_fun h m
  · rintro ⟨e, he⟩
    refine ⟨toConjAct (ofLinearEquiv e.symm), ?_⟩
    rw [units_smul_def, ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul]
    ext m
    simpa using (congrArg e.symm (he (e.symm m))).symm

end Module.AEval'
