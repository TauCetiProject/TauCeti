/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.Span.Semilinear

/-!
# Semilinear functoriality of exterior algebras

For a ring homomorphism `a : R →+* R'` between commutative rings and an `a`-semilinear map
`f : M →ₛₗ[a] M'` between modules, `ExteriorAlgebra.semilinearMap f` is the induced ring
homomorphism `⋀[R] M →+* ⋀[R'] M'` extending `a` on scalars and `f` on degree-one generators.

## Main definitions and results

* `ExteriorAlgebra.ringHom_ext`: specialization of `CliffordAlgebra.ringHom_ext` to
  `ExteriorAlgebra R M` in terms of `ExteriorAlgebra.ι R`.
* `ExteriorAlgebra.induction_of_span_eq_top`, `ExteriorAlgebra.ringHom_ext_of_span_eq_top`:
  induction and extensionality from scalars and a spanning family of degree-one generators.
* `ExteriorAlgebra.adjoin_range_sumElim_eq_top_of_span_eq_top`: over a smaller base ring, scalars
  and a spanning family of degree-one generators generate the exterior algebra.
* `ExteriorAlgebra.semilinearMap`, `ExteriorAlgebra.semilinearMap_algebraMap`,
  `ExteriorAlgebra.semilinearMap_ι`, `ExteriorAlgebra.semilinearMap_ιMulti`,
  `ExteriorAlgebra.semilinearMap_smul`,
  `ExteriorAlgebra.semilinearMapLinear`, `ExteriorAlgebra.semilinearMapLinear_apply`,
  `ExteriorAlgebra.semilinearMap_linearMap`, `ExteriorAlgebra.semilinearMap_id`,
  `ExteriorAlgebra.semilinearMap_comp`, `ExteriorAlgebra.semilinearMap_comp_apply`,
  `ExteriorAlgebra.semilinearMapLinear_id`, `ExteriorAlgebra.semilinearMapLinear_comp`,
  `ExteriorAlgebra.map_semilinearMap`,
  `ExteriorAlgebra.semilinearMap_map`,
  `ExteriorAlgebra.semilinearMap_map_smul`,
  `ExteriorAlgebra.semilinearMap_involute`,
  `ExteriorAlgebra.algebraMapInv_semilinearMap`: semilinear functoriality of
  `ExteriorAlgebra` and its compatibility with `ExteriorAlgebra.map`, identity, composition,
  grade involution, and `algebraMapInv`.
* `ExteriorAlgebra.map_bijective_iff`: `ExteriorAlgebra.map f` is bijective if and only if `f` is.
* `ExteriorAlgebra.semilinearMap_mem_exteriorPower`: `semilinearMap f` preserves the exterior
  degree.
* `ExteriorAlgebra.liftSemilinear`: for an algebra homomorphism `f : S →ₐ[k] B` into an algebra
  which need not be commutative, the algebra homomorphism `⋀[S] M →ₐ[k] B` extending `f` and an
  `f`-semilinear map `φ : M → B` whose values, on a family spanning `M`, commute with those of `f`,
  square to zero and pairwise anticommute.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.exteriorRingHom_ext`, `New.Variety.exteriorMap`, `New.Variety.exteriorMap_iota`,
`New.Variety.exteriorMap_smul`) and `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`New.Variety.algebraMapInv_exteriorMap`).
-/

public section

open CliffordAlgebra

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace ExteriorAlgebra

section RingHomExt

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- A ring homomorphism out of an exterior algebra is determined by its values on scalars and on
the degree-one generators `ExteriorAlgebra.ι R v`. -/
theorem ringHom_ext {S : Type u₃} [Semiring S] {f g : ExteriorAlgebra R M →+* S}
    (h_scalar : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h_gen : ∀ v : M, f (ExteriorAlgebra.ι R v) = g (ExteriorAlgebra.ι R v)) :
    f = g :=
  CliffordAlgebra.ringHom_ext h_scalar h_gen

/-- Induction principle for an exterior algebra `ExteriorAlgebra R M` from a family `v` spanning
`M`: it suffices to treat scalars, the generators `ExteriorAlgebra.ι R (v i)`, products and sums. -/
theorem induction_of_span_eq_top {σ : Type*} {v : σ → M}
    (hv : Submodule.span R (Set.range v) = ⊤) {motive : ExteriorAlgebra R M → Prop}
    (algebraMap : ∀ r : R, motive (algebraMap R _ r))
    (ι : ∀ i, motive (ExteriorAlgebra.ι R (v i)))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : ExteriorAlgebra R M) :
    motive x :=
  CliffordAlgebra.induction_of_span_eq_top hv algebraMap ι mul add x

/-- A ring homomorphism out of an exterior algebra is determined by its values on scalars and on
the generators `ExteriorAlgebra.ι R (v i)`, for a family `v` spanning the module. -/
theorem ringHom_ext_of_span_eq_top {S : Type u₃} [Semiring S] {σ : Type*} {v : σ → M}
    (hv : Submodule.span R (Set.range v) = ⊤) {f g : ExteriorAlgebra R M →+* S}
    (h_scalar : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h_gen : ∀ i, f (ExteriorAlgebra.ι R (v i)) = g (ExteriorAlgebra.ι R (v i))) :
    f = g :=
  CliffordAlgebra.ringHom_ext_of_span_eq_top hv h_scalar h_gen

/-- Over a ring `k` of which `R` is an algebra, the exterior algebra `ExteriorAlgebra R M` is
generated by the scalars from `R` and the generators `ExteriorAlgebra.ι R (v i)`, for a family `v`
spanning `M` over `R`. -/
theorem adjoin_range_sumElim_eq_top_of_span_eq_top (k : Type*) [CommSemiring k] [Algebra k R]
    [Module k M] [IsScalarTower k R M] {σ : Type*} {v : σ → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Algebra.adjoin k (Set.range (Sum.elim (algebraMap R (ExteriorAlgebra R M))
      fun i ↦ ExteriorAlgebra.ι R (v i))) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  induction x using induction_of_span_eq_top hv with
  | algebraMap r => exact Algebra.subset_adjoin ⟨.inl r, rfl⟩
  | ι i => exact Algebra.subset_adjoin ⟨.inr i, rfl⟩
  | mul x y hx hy => exact mul_mem (hx trivial) (hy trivial)
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

end RingHomExt

section LiftSemilinear

variable {k S M B σ : Type*} [CommSemiring k] [CommRing S] [Algebra k S] [AddCommGroup M]
  [Module S M] [Module k M] [IsScalarTower k S M] [Semiring B] [Algebra k B]

private theorem exists_liftSemilinear (f : S →ₐ[k] B) (φ : M →ₛₗ[(f : S →+* B)] B) {v : σ → M}
    (hv : Submodule.span S (Set.range v) = ⊤) (hcomm : ∀ s i, Commute (f s) (φ (v i)))
    (hsq : ∀ i, φ (v i) * φ (v i) = 0)
    (hanti : ∀ i j, i ≠ j → φ (v i) * φ (v j) + φ (v j) * φ (v i) = 0) :
    ∃ F : ExteriorAlgebra S M →ₐ[k] B,
      (∀ s, F (algebraMap S _ s) = f s) ∧ ∀ m, F (ExteriorAlgebra.ι S m) = φ m := by
  have hcomm' := φ.commute_of_span_range_eq_top hv hcomm
  -- The values of `f` are central in their centralizer `C`, which is thus an `S`-algebra.
  let C := Subalgebra.centralizer k (Set.range f)
  let fC : S →ₐ[k] C := f.codRestrict C (Subalgebra.apply_mem_centralizer_range k f)
  let : Algebra S C := fC.toRingHom.toAlgebra' fun s c ↦ Subtype.ext <|
    (Subalgebra.mem_centralizer_iff k).mp c.property (f s) ⟨s, rfl⟩
  have : IsScalarTower k S C := IsScalarTower.of_algebraMap_eq' fC.comp_algebraMap.symm
  let φC : M →ₗ[S] C :=
    { toFun m := ⟨φ m, (Subalgebra.mem_centralizer_iff k).mpr <| by
        rintro _ ⟨s, rfl⟩
        exact hcomm' s m⟩
      map_add' x y := Subtype.ext <| map_add φ x y
      map_smul' s x := Subtype.ext <| by
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra', fC] }
  let F := ExteriorAlgebra.lift S ⟨φC, fun m ↦ Subtype.ext <|
    φ.mul_self_eq_zero_of_span_range_eq_top hv hcomm hsq hanti m⟩
  refine ⟨C.val.comp (F.restrictScalars k), fun s ↦ congrArg Subtype.val (F.commutes s),
    fun m ↦ ?_⟩
  simp [F, φC]

/-- **Lifting a semilinear map to an exterior algebra.** Let `f : S →ₐ[k] B` be a homomorphism into
a `k`-algebra, not necessarily commutative, and let `φ : M → B` be `f`-semilinear, so that
`φ (s • m) = f s * φ m`. Suppose that on a family `v` spanning `M` the values of `φ` commute with
those of `f`, square to zero and pairwise anticommute. Then `f` and `φ` extend to a homomorphism of
`k`-algebras `⋀[S] M → B`. For commutative `S`-algebras `B` and the structure map `f` this is
`ExteriorAlgebra.lift`. -/
noncomputable def liftSemilinear (f : S →ₐ[k] B) (φ : M →ₛₗ[(f : S →+* B)] B) {v : σ → M}
    (hv : Submodule.span S (Set.range v) = ⊤) (hcomm : ∀ s i, Commute (f s) (φ (v i)))
    (hsq : ∀ i, φ (v i) * φ (v i) = 0)
    (hanti : ∀ i j, i ≠ j → φ (v i) * φ (v j) + φ (v j) * φ (v i) = 0) :
    ExteriorAlgebra S M →ₐ[k] B :=
  (exists_liftSemilinear f φ hv hcomm hsq hanti).choose

/-- `liftSemilinear f φ` extends `f` on scalars. -/
@[simp]
theorem liftSemilinear_algebraMap (f : S →ₐ[k] B) (φ : M →ₛₗ[(f : S →+* B)] B) {v : σ → M}
    (hv : Submodule.span S (Set.range v) = ⊤) (hcomm : ∀ s i, Commute (f s) (φ (v i)))
    (hsq : ∀ i, φ (v i) * φ (v i) = 0)
    (hanti : ∀ i j, i ≠ j → φ (v i) * φ (v j) + φ (v j) * φ (v i) = 0) (s : S) :
    liftSemilinear f φ hv hcomm hsq hanti (algebraMap S _ s) = f s :=
  (exists_liftSemilinear f φ hv hcomm hsq hanti).choose_spec.1 s

/-- `liftSemilinear f φ` sends a generator `ι S m` to `φ m`. -/
@[simp]
theorem liftSemilinear_ι (f : S →ₐ[k] B) (φ : M →ₛₗ[(f : S →+* B)] B) {v : σ → M}
    (hv : Submodule.span S (Set.range v) = ⊤) (hcomm : ∀ s i, Commute (f s) (φ (v i)))
    (hsq : ∀ i, φ (v i) * φ (v i) = 0)
    (hanti : ∀ i j, i ≠ j → φ (v i) * φ (v j) + φ (v j) * φ (v i) = 0) (m : M) :
    liftSemilinear f φ hv hcomm hsq hanti (ExteriorAlgebra.ι S m) = φ m :=
  (exists_liftSemilinear f φ hv hcomm hsq hanti).choose_spec.2 m

/-- `liftSemilinear f φ` turns multiplication by a scalar `s` into left multiplication by `f s`. -/
@[simp]
theorem liftSemilinear_smul (f : S →ₐ[k] B) (φ : M →ₛₗ[(f : S →+* B)] B) {v : σ → M}
    (hv : Submodule.span S (Set.range v) = ⊤) (hcomm : ∀ s i, Commute (f s) (φ (v i)))
    (hsq : ∀ i, φ (v i) * φ (v i) = 0)
    (hanti : ∀ i j, i ≠ j → φ (v i) * φ (v j) + φ (v j) * φ (v i) = 0) (s : S)
    (x : ExteriorAlgebra S M) :
    liftSemilinear f φ hv hcomm hsq hanti (s • x) =
      f s * liftSemilinear f φ hv hcomm hsq hanti x := by
  rw [Algebra.smul_def, map_mul, liftSemilinear_algebraMap]

end LiftSemilinear

section Semilinear

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- The ring homomorphism `ExteriorAlgebra R M →+* ExteriorAlgebra R' M'` induced by an
`a`-semilinear map `f : M →ₛₗ[a] M'`. -/
noncomputable def semilinearMap (f : M →ₛₗ[a] M') :
    ExteriorAlgebra R M →+* ExteriorAlgebra R' M' :=
  -- Under `Algebra.compHom _ a`, `r • y = a r • y` definitionally, so `ι R' ∘ₛₗ f` is `R`-linear.
  let : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ a
  (ExteriorAlgebra.lift R
    ⟨⟨(ExteriorAlgebra.ι R' ∘ₛₗ f).toAddHom,
      (ExteriorAlgebra.ι R' ∘ₛₗ f).map_smul'⟩, by simp⟩).toRingHom

/-- `semilinearMap f` extends `a` on scalars. -/
@[simp]
theorem semilinearMap_algebraMap (f : M →ₛₗ[a] M') (r : R) :
    semilinearMap f (algebraMap R _ r) = algebraMap R' _ (a r) := by
  -- Under `Algebra.compHom _ a`, `algebraMap R _ r` is `a r` embedded into the target.
  let : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ a
  exact (ExteriorAlgebra.lift R _).commutes r

/-- `semilinearMap f` sends a generator `ι R v` to `ι R' (f v)`. -/
@[simp]
theorem semilinearMap_ι (f : M →ₛₗ[a] M') (v : M) :
    semilinearMap f (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R' (f v) := by
  simp [semilinearMap]

/-- `ExteriorAlgebra.semilinearMap f` commutes with `ExteriorAlgebra.ιMulti`. -/
@[simp]
theorem semilinearMap_ιMulti (f : M →ₛₗ[a] M') (n : ℕ) (v : Fin n → M) :
    semilinearMap f (ιMulti R n v) = ιMulti R' n (f ∘ v) := by
  simp only [ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def, semilinearMap_ι]

/-- `semilinearMap f` is `a`-semilinear on scalar multiplication. -/
@[simp]
theorem semilinearMap_smul (f : M →ₛₗ[a] M') (r : R) (x : ExteriorAlgebra R M) :
    semilinearMap f (r • x) = a r • semilinearMap f x := by
  rw [Algebra.smul_def, map_mul, semilinearMap_algebraMap, ← Algebra.smul_def]

/-- `semilinearMap f` bundled as an `a`-semilinear map
`ExteriorAlgebra R M →ₛₗ[a] ExteriorAlgebra R' M'`. -/
noncomputable def semilinearMapLinear (f : M →ₛₗ[a] M') :
    ExteriorAlgebra R M →ₛₗ[a] ExteriorAlgebra R' M' where
  toFun := semilinearMap f
  map_add' := map_add (semilinearMap f)
  map_smul' := semilinearMap_smul f

/-- `semilinearMapLinear f` acts as `semilinearMap f`. -/
@[simp]
theorem semilinearMapLinear_apply (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMapLinear f x = semilinearMap f x := by rfl

/-- Composition law for `semilinearMap` on two composable semilinear maps. -/
theorem semilinearMap_comp {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    semilinearMap (g ∘ₛₗ f) = (semilinearMap g).comp (semilinearMap f) :=
  ringHom_ext
    (fun r ↦ by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b) (σ₁₃ := c)])
    (fun v ↦ by simp)

/-- Applied composition law for `semilinearMap`. -/
theorem semilinearMap_comp_apply {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMap (g ∘ₛₗ f) x = semilinearMap g (semilinearMap f x) :=
  DFunLike.congr_fun (semilinearMap_comp g f) x

/-- Composition law for `semilinearMapLinear` on two composable semilinear maps. -/
theorem semilinearMapLinear_comp {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    semilinearMapLinear (g ∘ₛₗ f) = semilinearMapLinear g ∘ₛₗ semilinearMapLinear f :=
  LinearMap.ext (semilinearMap_comp_apply g f)

/-- `semilinearMap f` commutes with the grade involution `CliffordAlgebra.involute`. -/
@[simp]
theorem semilinearMap_involute (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMap f (involute x) = involute (semilinearMap f x) := by
  have h : (semilinearMap f).comp involute.toRingHom =
      involute.toRingHom.comp (semilinearMap f) :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  exact DFunLike.congr_fun h x

/-- `semilinearMap f` acts on the scalar (degree-zero) component via `a`. -/
@[simp]
theorem algebraMapInv_semilinearMap (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (semilinearMap f x) =
      a (ExteriorAlgebra.algebraMapInv x) := by
  have h : (ExteriorAlgebra.algebraMapInv (R := R') (M := M')).toRingHom.comp
        (semilinearMap f) =
      a.comp (ExteriorAlgebra.algebraMapInv (R := R) (M := M)).toRingHom :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [ExteriorAlgebra.algebraMapInv_ι])
  exact DFunLike.congr_fun h x

/-- `semilinearMap f` preserves the exterior degree: it carries `⋀[R]^n M` into `⋀[R']^n M'`. -/
theorem semilinearMap_mem_exteriorPower (f : M →ₛₗ[a] M') {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) : semilinearMap f x ∈ ⋀[R']^n M' := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [semilinearMap_algebraMap, exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y i _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, semilinearMap_ι, exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx

end Semilinear

section Linear

variable {R : Type u₁} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- On an `R`-linear map, `semilinearMap` agrees with Mathlib's `ExteriorAlgebra.map`. -/
@[simp]
theorem semilinearMap_linearMap (f : M →ₗ[R] M') :
    semilinearMap f = (ExteriorAlgebra.map f).toRingHom :=
  ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- A linear map induces a bijective map of exterior algebras if and only if it is bijective. -/
@[simp]
theorem map_bijective_iff {f : M →ₗ[R] M'} :
    Function.Bijective (ExteriorAlgebra.map f) ↔ Function.Bijective f := by
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ ?_, map_surjective_iff.mp h.2⟩, fun h ↦ ⟨map_injective ?_,
    map_surjective_iff.mpr h.2⟩⟩
  · exact (ExteriorAlgebra.ι_inj R x y).mp (h.1 (by simp [hxy]))
  · let e := LinearEquiv.ofBijective f h
    exact ⟨e.symm.toLinearMap, LinearMap.ext e.symm_apply_apply⟩

end Linear

section LinearComp

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂} {M'' : Type v₃}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R' M''] {a : R →+* R'}

/-- Postcomposing `semilinearMap f` with `ExteriorAlgebra.map g` gives `semilinearMap (g ∘ₛₗ f)`. -/
@[simp]
theorem map_semilinearMap (g : M' →ₗ[R'] M'') (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map g (semilinearMap f x) = semilinearMap (g ∘ₛₗ f) x := by
  simpa [semilinearMap_linearMap] using (semilinearMap_comp_apply g f x).symm

/-- Precomposing `semilinearMap f` with `ExteriorAlgebra.map g` gives `semilinearMap (f ∘ₛₗ g)`. -/
@[simp]
theorem semilinearMap_map {M₁ : Type v₃} [AddCommGroup M₁] [Module R M₁]
    (f : M₁ →ₛₗ[a] M') (g : M →ₗ[R] M₁) (x : ExteriorAlgebra R M) :
    semilinearMap f (ExteriorAlgebra.map g x) = semilinearMap (f ∘ₛₗ g) x := by
  simpa [semilinearMap_linearMap] using (semilinearMap_comp_apply f g x).symm

/-- For any semilinear map `f : M →ₛₗ[a] M'`, `semilinearMap f` intertwines module scaling
`ExteriorAlgebra.map (r • LinearMap.id)` with `ExteriorAlgebra.map (a r • LinearMap.id)`. -/
theorem semilinearMap_map_smul (f : M →ₛₗ[a] M') (r : R) (x : ExteriorAlgebra R M) :
    semilinearMap f (ExteriorAlgebra.map (r • LinearMap.id) x) =
      ExteriorAlgebra.map (a r • LinearMap.id) (semilinearMap f x) := by
  rw [semilinearMap_map, map_semilinearMap]
  congr 2
  ext m
  simp

end LinearComp

section Id

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- The identity linear map induces the identity ring homomorphism on `ExteriorAlgebra R M`. -/
theorem semilinearMap_id :
    semilinearMap (LinearMap.id : M →ₗ[R] M) = RingHom.id (ExteriorAlgebra R M) := by
  simp

/-- The identity linear map induces the identity linear map on `ExteriorAlgebra R M`. -/
@[simp]
theorem semilinearMapLinear_id :
    semilinearMapLinear (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp

end Id

end ExteriorAlgebra
