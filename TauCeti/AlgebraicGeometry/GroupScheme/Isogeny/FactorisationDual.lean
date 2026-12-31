/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# The factorisation dual of an isogeny of commutative group schemes

For a locally finitely presented isogeny `f : A ⟶ B` of commutative group schemes of
constant degree `n`, its kernel is killed by `n`.
Multiplication by `n` therefore factors uniquely through `f`, giving a homomorphism
`factorisationDual f hf : B ⟶ A`. Both composites are multiplication by `n`, on their
respective group schemes. The construction uses fpqc descent, so also applies in
characteristics dividing the degree and over nonreduced bases.

Only one property of the degree enters the construction: that it kills the kernel of `f`. So the
factorisation `natCastFactorization f hf hn : B ⟶ A` of multiplication by `n` is defined for every
`n` which kills the kernel of `f`. The Verschiebung (`TauCeti.GroupScheme.verschiebung`) is the
factorisation of multiplication by `p` through the relative Frobenius, whose degree is a power of
`p` which may be larger than `p`.

Uniqueness of the factorisation gives the formal properties of the dual. It reverses
composition, commutes with arbitrary base change, and is computed on multiplication maps. If
multiplication by `n` on `A` is an isogeny of degree `n * k` and `B` is locally of finite type, the
dual is an isogeny of degree `k`. When the dual again has degree `n`, its own
factorisation dual is `f`.

For elliptic curves, apply this API to `A = E.toCommGrp` and `B = E'.toCommGrp`;
local finite presentation is automatic, and multiplication by `n` has degree `n²`. This gives the
factorisation construction before comparison with the Picard dual.

## Main definitions

* `TauCeti.GroupScheme.natCastFactorization`: the factorisation `B ⟶ A` of multiplication by `n`
  through an isogeny `f : A ⟶ B` whose kernel is killed by `n`.
* `TauCeti.GroupScheme.factorisationDual`: the factorisation dual `B ⟶ A` of an isogeny
  `f : A ⟶ B` of constant degree.

## Main results

* `TauCeti.GroupScheme.comp_natCastFactorization`,
  `TauCeti.GroupScheme.natCastFactorization_comp` and `TauCeti.GroupScheme.eq_natCastFactorization`:
  both composites of `f` with the factorisation are multiplication by `n`, and its uniqueness.
* `TauCeti.GroupScheme.kernel_ι_pow_eq_one_of_comp_eq`: conversely, if multiplication by `n` factors
  through `f`, then the kernel of `f` is killed by `n`.
* `TauCeti.GroupScheme.isIsogeny_natCastFactorization` and
  `TauCeti.GroupScheme.isogenyOfDegree_natCastFactorization`: the factorisation is an isogeny, and
  its degree.
* `TauCeti.GroupScheme.pullback_mapCommGrp_map_natCastFactorization`: the factorisation commutes
  with arbitrary base change.
* `TauCeti.GroupScheme.comp_factorisationDual`, `TauCeti.GroupScheme.factorisationDual_comp`:
  both composites of `f` with its dual are multiplication by the degree.
* `TauCeti.GroupScheme.eq_factorisationDual`: uniqueness of the factorisation.
* `TauCeti.GroupScheme.isogenyOfDegree_factorisationDual`: the dual is an isogeny, and its
  degree.
* `TauCeti.GroupScheme.factorisationDual_factorisationDual`: involutivity.
* `TauCeti.GroupScheme.factorisationDual_comp_eq_comp`: the dual of a composite is the composite
  of the duals in the opposite order.
* `TauCeti.GroupScheme.factorisationDual_intCast`: the dual of multiplication by `m`.
* `TauCeti.GroupScheme.pullback_mapCommGrp_map_factorisationDual`: compatibility with arbitrary
  base change.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {A B : CommGrp (Over S)} (f : A ⟶ B) {n : ℕ}

/-! ### Factoring multiplication by `n` through an isogeny whose kernel is killed by `n` -/

section NatCastFactorization

private theorem kernel_ι_comp_natCast_eq_zero_iff :
    kernel.ι f.hom ≫ (n : End A).asHom.hom = 0 ↔ (kernel.ι f.hom).hom.hom ^ n = 1 := by
  have h : (kernel.ι f.hom ≫ (n : End A).asHom.hom).hom.hom = (kernel.ι f.hom).hom.hom ^ n := by
    rw [Grp.comp_hom_hom, CommGrp.natCast_hom_hom_hom, MonObj.comp_pow, Category.comp_id]
  have h0 : (0 : kernel f.hom ⟶ A.toGrp).hom.hom = 1 := by simp [CategoryTheory.Hom.one_def]
  rw [← h, ← h0]
  exact ⟨fun hk ↦ by rw [hk], Grp.hom_ext _ _⟩

/-- If multiplication by `n` on `A` factors through `f : A ⟶ B`, then the kernel of `f` is killed by
`n`. This is the converse of the existence of `natCastFactorization`. -/
theorem kernel_ι_pow_eq_one_of_comp_eq {f : A ⟶ B} (g : B ⟶ A) (h : f ≫ g = (n : End A).asHom) :
    (kernel.ι f.hom).hom.hom ^ n = 1 := by
  rw [← kernel_ι_comp_natCast_eq_zero_iff, ← h, CommGrp.comp_hom, kernel.condition_assoc, zero_comp]

private noncomputable def factorisationLift (hf : IsIsogeny f.hom)
    (hn : (kernel.ι f.hom).hom.hom ^ n = 1) :=
  have := hf.isFinite
  have := hf.flat
  have := hf.surjective
  CokernelCofork.IsColimit.desc' (isColimitKernelCofork f.hom)
    (n : End A).asHom.hom ((kernel_ι_comp_natCast_eq_zero_iff f).2 hn)

/-- **Multiplication by `n` factors through an isogeny whose kernel is killed by `n`.** For an
isogeny `f : A ⟶ B` of commutative group schemes whose kernel is killed by `n`, this is the unique
homomorphism `B ⟶ A` whose composite with `f` is multiplication by `n` on `A`
(`comp_natCastFactorization`, `eq_natCastFactorization`). -/
noncomputable def natCastFactorization (hf : IsIsogeny f.hom)
    (hn : (kernel.ι f.hom).hom.hom ^ n = 1) : B ⟶ A :=
  InducedCategory.homMk (factorisationLift f hf hn).val

variable (hf : IsIsogeny f.hom) (hn : (kernel.ι f.hom).hom.hom ^ n = 1)

/-- Composing `f : A ⟶ B` with the factorisation `B ⟶ A` of `[n]` through `f` is `[n]` on `A`. -/
@[reassoc (attr := simp)]
theorem comp_natCastFactorization : f ≫ natCastFactorization f hf hn = (n : End A).asHom :=
  InducedCategory.hom_ext (factorisationLift f hf hn).property

/-- A homomorphism `B ⟶ A` whose composite with `f` is `[n]` equals the factorisation of `[n]`
through `f`. -/
theorem eq_natCastFactorization (g : B ⟶ A) (hg : f ≫ g = (n : End A).asHom) :
    g = natCastFactorization f hf hn := by
  have := hf.commGrp_epi
  rw [← cancel_epi f, hg, comp_natCastFactorization]

/-- Composing the factorisation `B ⟶ A` of `[n]` through `f : A ⟶ B` with `f` is `[n]` on `B`. -/
@[reassoc (attr := simp)]
theorem natCastFactorization_comp : natCastFactorization f hf hn ≫ f = (n : End B).asHom := by
  have := hf.commGrp_epi
  rw [← cancel_epi f, comp_natCastFactorization_assoc, End.natCast_asHom_comp]

/-- If `f : A ⟶ B` is an isogeny, multiplication by `n` on `A` is finite and `B` is locally of
finite type, then multiplication by `n` on `B` is finite. -/
private theorem isFinite_natCast_of_isIsogeny (hf : IsIsogeny f.hom)
    (hA : IsFinite (n : End A).asHom.hom.hom.hom.left) [LocallyOfFiniteType B.X.hom] :
    IsFinite (n : End B).asHom.hom.hom.hom.left := by
  have := hf.isFinite
  have := hf.surjective
  have : LocallyOfFiniteType ((n : End B).asHom.hom.hom.hom.left ≫ B.X.hom) := by
    rw [Over.w]; infer_instance
  have := locallyOfFiniteType_of_comp (n : End B).asHom.hom.hom.hom.left B.X.hom
  have h : f.hom.hom.hom.left ≫ (n : End B).asHom.hom.hom.hom.left =
      (n : End A).asHom.hom.hom.hom.left ≫ f.hom.hom.hom.left := by
    simp only [← Over.comp_left, ← Grp.comp_hom_hom, ← CommGrp.comp_hom, End.natCast_asHom_comp]
  exact (IsFinite.iff_of_commSq h).2 hA

/-- **The factorisation of `[n]` through an isogeny is an isogeny.** Let `f : A ⟶ B` be an isogeny
whose kernel is killed by `n`. If multiplication by `n` on `A` is an isogeny and `B` is locally of
finite type, then the factorisation `B ⟶ A` of `[n]` through `f` is an isogeny. -/
theorem isIsogeny_natCastFactorization (hA : IsIsogeny (n : End A).asHom.hom)
    [LocallyOfFiniteType B.X.hom] : IsIsogeny (natCastFactorization f hf hn).hom := by
  have := hf.isFinite
  have := hf.surjective
  have := hA.flat
  have := hA.surjective
  have := isFinite_natCast_of_isIsogeny f hf hA.isFinite
  let g := natCastFactorization f hf hn
  -- The composites of `f` with `g`, as morphisms of schemes, are multiplication by `n`.
  have hA' : f.hom.hom.hom.left ≫ g.hom.hom.hom.left = (n : End A).asHom.hom.hom.hom.left := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, ← CommGrp.comp_hom, comp_natCastFactorization]
  have hB' : g.hom.hom.hom.left ≫ f.hom.hom.hom.left = (n : End B).asHom.hom.hom.hom.left := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, ← CommGrp.comp_hom, natCastFactorization_comp]
  have : IsFinite (g.hom.hom.hom.left ≫ f.hom.hom.hom.left) := by rwa [hB']
  have : Flat (f.hom.hom.hom.left ≫ g.hom.hom.hom.left) := by rwa [hA']
  have : Surjective (f.hom.hom.hom.left ≫ g.hom.hom.hom.left) := by rwa [hA']
  have := hf.flat
  exact (isIsogeny_iff _).mpr ⟨IsFinite.of_comp _ f.hom.hom.hom.left,
    Flat.of_comp_surjective f.hom.hom.hom.left _, Surjective.of_comp f.hom.hom.hom.left _⟩

/-- **The degree of the factorisation of `[n]` through an isogeny.** Let `f : A ⟶ B` be an isogeny
of degree `m` whose kernel is killed by `n`. If multiplication by `n` on `A` is an isogeny of degree
`m * k` and `B` is locally of finite type, then the factorisation `B ⟶ A` of `[n]` through `f` is an
isogeny of degree `k`. -/
theorem isogenyOfDegree_natCastFactorization {m k : ℕ} (hf : IsogenyOfDegree f.hom m)
    (hA : IsogenyOfDegree (n : End A).asHom.hom (m * k)) [LocallyOfFiniteType B.X.hom] :
    IsogenyOfDegree (natCastFactorization f hf.isIsogeny hn).hom k := by
  have hg := isIsogeny_natCastFactorization f hf.isIsogeny hn hA.isIsogeny
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have := hf.isIsogeny.surjective
  have := hg.isFinite
  have := hg.flat
  refine ⟨hg, fun s ↦ ?_⟩
  -- Degrees multiply along `f ≫ g = [n]`, and the degree `m` of `f` is positive.
  have hm : 0 < m := hf.degree_eq s ▸ degree_pos f.hom s
  have h := degree_comp f.hom (natCastFactorization f hf.isIsogeny hn).hom s
  rw [← CommGrp.comp_hom, comp_natCastFactorization, hA.degree_eq, hf.degree_eq] at h
  exact (Nat.eq_of_mul_eq_mul_left hm h).symm

/-- **The factorisation of `[n]` commutes with base change.** For an isogeny `f` whose kernel is
killed by `n` and a morphism `s : T ⟶ S`, the base change along `s` of the factorisation of `[n]`
through `f` is the factorisation of `[n]` through the base change of `f`. -/
theorem pullback_mapCommGrp_map_natCastFactorization {T : Scheme.{u}} (s : T ⟶ S)
    (hf : IsIsogeny f.hom) (hn : (kernel.ι f.hom).hom.hom ^ n = 1)
    (hf' : IsIsogeny ((Over.pullback s).mapCommGrp.map f).hom)
    (hn' : (kernel.ι ((Over.pullback s).mapCommGrp.map f).hom).hom.hom ^ n = 1) :
    (Over.pullback s).mapCommGrp.map (natCastFactorization f hf hn) =
      natCastFactorization ((Over.pullback s).mapCommGrp.map f) hf' hn' := by
  refine eq_natCastFactorization _ hf' hn' _ ?_
  rw [← Functor.map_comp, comp_natCastFactorization, Functor.mapCommGrp_map_natCast]

end NatCastFactorization

/-! ### The factorisation dual -/

variable [LocallyOfFinitePresentation f.hom.hom.hom.left]

/-- The factorisation dual of a constant-degree isogeny, characterized by
`comp_factorisationDual`: the factorisation of multiplication by the degree, which kills the kernel
by Deligne's theorem. It is a homomorphism from `B` to `A`. -/
noncomputable def factorisationDual (hf : IsogenyOfDegree f.hom n) : B ⟶ A :=
  natCastFactorization f hf.isIsogeny hf.kernel_ι_pow_eq_one

/-- The factorisation dual of an isogeny of degree `n` is the factorisation of multiplication by `n`
through it. -/
theorem factorisationDual_def (hf : IsogenyOfDegree f.hom n) :
    factorisationDual f hf = natCastFactorization f hf.isIsogeny hf.kernel_ι_pow_eq_one :=
  (rfl)

/-- Composing `f : A ⟶ B` with its factorisation dual `B ⟶ A` is `[n]` on `A`. -/
@[reassoc]
theorem comp_factorisationDual (hf : IsogenyOfDegree f.hom n) :
    f ≫ factorisationDual f hf = (n : End A).asHom := by
  rw [factorisationDual_def, comp_natCastFactorization]

/-- A homomorphism `B ⟶ A` whose composite with `f` is `[n]` equals the factorisation dual. -/
theorem eq_factorisationDual (hf : IsogenyOfDegree f.hom n)
    (g : B ⟶ A) (hg : f ≫ g = (n : End A).asHom) :
    g = factorisationDual f hf := by
  rw [factorisationDual_def]
  exact eq_natCastFactorization f _ _ g hg

/-- Composing the factorisation dual `B ⟶ A` with `f : A ⟶ B` is `[n]` on `B`. -/
@[reassoc]
theorem factorisationDual_comp (hf : IsogenyOfDegree f.hom n) :
    factorisationDual f hf ≫ f = (n : End B).asHom := by
  rw [factorisationDual_def, natCastFactorization_comp]

/-! ### Isogeny, degree and involutivity -/

/-- **The factorisation dual is an isogeny.** Let `f : A ⟶ B` be an isogeny of degree `n`. If
multiplication by `n` on `A` is an isogeny of degree `n * k` and `B` is locally of finite type,
then the factorisation dual `B ⟶ A` is an isogeny of degree `k`. For elliptic curves,
multiplication by `n` has degree `n²`, so the dual of an isogeny of degree `n` again has degree
`n`. -/
theorem isogenyOfDegree_factorisationDual (hf : IsogenyOfDegree f.hom n) {k : ℕ}
    (hA : IsogenyOfDegree (n : End A).asHom.hom (n * k)) [LocallyOfFiniteType B.X.hom] :
    IsogenyOfDegree (factorisationDual f hf).hom k := by
  rw [factorisationDual_def]
  exact isogenyOfDegree_natCastFactorization f _ hf hA

/-- **The factorisation dual is involutive.** If the factorisation dual of an isogeny `f` of
degree `n` is again an isogeny of degree `n`, then its own factorisation dual is `f`. -/
@[simp]
theorem factorisationDual_factorisationDual (hf : IsogenyOfDegree f.hom n)
    [LocallyOfFinitePresentation (factorisationDual f hf).hom.hom.hom.left]
    (hf' : IsogenyOfDegree (factorisationDual f hf).hom n) :
    factorisationDual (factorisationDual f hf) hf' = f :=
  (eq_factorisationDual _ hf' f (factorisationDual_comp f hf)).symm

/-! ### Composition and multiplication maps -/

/-- **The factorisation dual reverses composition.** For isogenies `f : A ⟶ B` of degree `m`
and `g : B ⟶ C` of degree `n`, the factorisation dual of `f ≫ g : A ⟶ C`, of degree `m * n`, is
the composite `C ⟶ B ⟶ A` of the factorisation duals of `g` and of `f`. -/
theorem factorisationDual_comp_eq_comp {C : CommGrp (Over S)} (g : B ⟶ C)
    [LocallyOfFinitePresentation g.hom.hom.hom.left]
    [LocallyOfFinitePresentation (f ≫ g).hom.hom.hom.left] {m : ℕ}
    (hf : IsogenyOfDegree f.hom m) (hg : IsogenyOfDegree g.hom n)
    (hfg : IsogenyOfDegree (f ≫ g).hom (m * n)) :
    factorisationDual (f ≫ g) hfg = factorisationDual g hg ≫ factorisationDual f hf := by
  refine (eq_factorisationDual _ hfg _ ?_).symm
  rw [Category.assoc, comp_factorisationDual_assoc, ← End.natCast_asHom_comp_assoc,
    comp_factorisationDual, ← End.mul_asHom, ← Nat.cast_mul, mul_comm]

/-- **The factorisation dual of a multiplication map.** If multiplication by an integer `m` is an
isogeny of degree `d` with `d = m * k`, then its factorisation dual is multiplication by `k`. For
elliptic curves, multiplication by `m ≠ 0` has degree `m²`, so it is its own factorisation dual. -/
theorem factorisationDual_intCast (m k : ℤ) {d : ℕ}
    [LocallyOfFinitePresentation (m : End A).asHom.hom.hom.hom.left]
    (h : IsogenyOfDegree (m : End A).asHom.hom d) (hd : (d : ℤ) = m * k) :
    factorisationDual (m : End A).asHom h = (k : End A).asHom := by
  refine (eq_factorisationDual _ h _ ?_).symm
  rw [← End.mul_asHom, ← Int.cast_mul, mul_comm, ← hd, Int.cast_natCast]

/-! ### Base change -/

/-- **The factorisation dual commutes with base change.** For an isogeny `f` of degree `n` and a
morphism `s : T ⟶ S`, the factorisation dual of the base change of `f` along `s` is the base change
of the factorisation dual of `f`. -/
theorem pullback_mapCommGrp_map_factorisationDual {T : Scheme.{u}} (s : T ⟶ S)
    (hf : IsogenyOfDegree f.hom n)
    [LocallyOfFinitePresentation ((Over.pullback s).mapCommGrp.map f).hom.hom.hom.left]
    (hf' : IsogenyOfDegree ((Over.pullback s).mapCommGrp.map f).hom n) :
    (Over.pullback s).mapCommGrp.map (factorisationDual f hf) =
      factorisationDual ((Over.pullback s).mapCommGrp.map f) hf' := by
  rw [factorisationDual_def, factorisationDual_def, pullback_mapCommGrp_map_natCastFactorization]

end TauCeti.GroupScheme
