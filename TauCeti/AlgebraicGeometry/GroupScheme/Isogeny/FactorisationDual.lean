/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Finite
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# The factorisation dual of an isogeny of commutative group schemes

For an isogeny `f : A ⟶ B` of commutative group schemes of constant degree `n`, its kernel is
killed by `n`. Multiplication by `n` therefore factors uniquely through `f`, giving a homomorphism
`factorisationDual f hf : B ⟶ A`. Both composites are multiplication by `n`, on their
respective group schemes. The construction uses fpqc descent, so also applies in
characteristics dividing the degree and over nonreduced bases.

Only one property of the degree enters the construction: that it kills the kernel of `f`. So the
factorisation `natCastFactorization f hn : B ⟶ A` of multiplication by `n` is defined for every
quasi-compact, flat and surjective homomorphism `f`, finite or not, and every `n` which kills its
kernel. The Verschiebung (`CategoryTheory.CommGrp.verschiebung`) is the factorisation of
multiplication by `p` through the relative Frobenius, whose degree is a power of `p` which may be
larger than `p`.

Uniqueness of the factorisation gives the formal properties of the dual. It reverses
composition, commutes with arbitrary base change, and is computed on multiplication maps. If
multiplication by `n` on `A` is an isogeny of degree `n * k`, the dual is an isogeny of degree `k`.
When the dual again has degree `n`, its own factorisation dual is `f`.

For elliptic curves, apply this API to `A = E.toCommGrp` and `B = E'.toCommGrp`; multiplication by
`n` has degree `n²`. This gives the factorisation construction before comparison with the Picard
dual.

## Main definitions

* `TauCeti.GroupScheme.natCastFactorization`: the factorisation `B ⟶ A` of multiplication by `n`
  through a quasi-compact, flat and surjective homomorphism `f : A ⟶ B` whose kernel is killed by
  `n`.
* `TauCeti.GroupScheme.factorisationDual`: the factorisation dual `B ⟶ A` of an isogeny
  `f : A ⟶ B` of constant degree.

## Main results

* `TauCeti.GroupScheme.comp_natCastFactorization`,
  `TauCeti.GroupScheme.natCastFactorization_comp` and `TauCeti.GroupScheme.eq_natCastFactorization`:
  both composites of `f` with the factorisation are multiplication by `n`, and its uniqueness.
* `TauCeti.GroupScheme.kernel_ι_pow_eq_one_of_comp_eq`: conversely, if multiplication by `n` factors
  through `f`, then the kernel of `f` is killed by `n`.
* `TauCeti.GroupScheme.isIsogeny_natCastFactorization`: if `f` and multiplication by `n` on `A` are
  isogenies and multiplication by `n` on `B` is locally of finite type, then the factorisation is an
  isogeny.
* `TauCeti.GroupScheme.isogenyOfDegree_natCastFactorization`: if `f` is an isogeny of degree `m` and
  multiplication by `n` on `A` is one of degree `m * k`, then the factorisation is an isogeny of
  degree `k`.
* `TauCeti.GroupScheme.pullback_mapCommGrp_map_natCastFactorization`: the factorisation commutes
  with arbitrary base change.
* `TauCeti.GroupScheme.comp_factorisationDual`, `TauCeti.GroupScheme.factorisationDual_comp`:
  both composites of `f` with its dual are multiplication by the degree.
* `TauCeti.GroupScheme.eq_factorisationDual`: uniqueness of the factorisation.
* `TauCeti.GroupScheme.isogenyOfDegree_factorisationDual`: if multiplication by `n` on `A` is an
  isogeny of degree `n * k`, then the dual of an isogeny of degree `n` is an isogeny of degree `k`.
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

/-! ### Factoring multiplication by `n` through a homomorphism whose kernel is killed by `n` -/

section NatCastFactorization

/-- If multiplication by `n` on `A` factors through `f : A ⟶ B`, then the kernel of `f` is killed by
`n`. This is the converse of the existence of `natCastFactorization`. -/
theorem kernel_ι_pow_eq_one_of_comp_eq {f : A ⟶ B} (g : B ⟶ A) (h : f ≫ g = (n : End A).asHom) :
    (kernel.ι f.hom).hom.hom ^ n = 1 := by
  rw [← CommGrp.comp_natCast_hom_eq_zero_iff, ← h, CommGrp.comp_hom, kernel.condition_assoc,
    zero_comp]

variable [QuasiCompact f.hom.hom.hom.left] [Flat f.hom.hom.hom.left] [Surjective f.hom.hom.hom.left]

private noncomputable def factorisationLift (hn : (kernel.ι f.hom).hom.hom ^ n = 1) :=
  CokernelCofork.IsColimit.desc' (isColimitKernelCofork f.hom)
    (n : End A).asHom.hom ((CommGrp.comp_natCast_hom_eq_zero_iff _ n).2 hn)

/-- **Multiplication by `n` factors through a faithfully flat homomorphism whose kernel is killed by
`n`.** For a quasi-compact, flat and surjective homomorphism `f : A ⟶ B` of commutative group
schemes whose kernel is killed by `n`, for instance an isogeny, this is the unique homomorphism
`B ⟶ A` whose composite with `f` is multiplication by `n` on `A` (`comp_natCastFactorization`,
`eq_natCastFactorization`). -/
noncomputable def natCastFactorization (hn : (kernel.ι f.hom).hom.hom ^ n = 1) : B ⟶ A :=
  InducedCategory.homMk (factorisationLift f hn).val

variable (hn : (kernel.ι f.hom).hom.hom ^ n = 1)

/-- Composing `f : A ⟶ B` with the factorisation `B ⟶ A` of `[n]` through `f` is `[n]` on `A`. -/
@[reassoc (attr := simp)]
theorem comp_natCastFactorization : f ≫ natCastFactorization f hn = (n : End A).asHom :=
  InducedCategory.hom_ext (factorisationLift f hn).property

/-- A homomorphism `B ⟶ A` whose composite with `f` is `[n]` equals the factorisation of `[n]`
through `f`. -/
theorem eq_natCastFactorization (g : B ⟶ A) (hg : f ≫ g = (n : End A).asHom) :
    g = natCastFactorization f hn := by
  have := commGrp_epi_of_flat_of_surjective f
  rw [← cancel_epi f, hg, comp_natCastFactorization]

/-- Composing the factorisation `B ⟶ A` of `[n]` through `f : A ⟶ B` with `f` is `[n]` on `B`. -/
@[reassoc (attr := simp)]
theorem natCastFactorization_comp : natCastFactorization f hn ≫ f = (n : End B).asHom := by
  have := commGrp_epi_of_flat_of_surjective f
  rw [← cancel_epi f, comp_natCastFactorization_assoc, End.natCast_asHom_comp]

/-- **The factorisation of `[n]` commutes with base change.** For a quasi-compact, flat and
surjective homomorphism `f` whose kernel is killed by `n` and a morphism `s : T ⟶ S`, the base
change along `s` of the factorisation of `[n]` through `f` is the factorisation of `[n]` through the
base change of `f`, whose kernel is again killed by `n`
(`kernel_ι_pullback_mapGrp_map_pow_eq_one`). -/
theorem pullback_mapCommGrp_map_natCastFactorization {T : Scheme.{u}} (s : T ⟶ S) :
    (Over.pullback s).mapCommGrp.map (natCastFactorization f hn) =
      natCastFactorization ((Over.pullback s).mapCommGrp.map f)
        (kernel_ι_pullback_mapGrp_map_pow_eq_one s hn) := by
  refine eq_natCastFactorization _ _ _ ?_
  rw [← Functor.map_comp, comp_natCastFactorization, Functor.mapCommGrp_map_natCast]

/-- **The factorisation of `[n]` through an isogeny is an isogeny.** Let `f : A ⟶ B` be an isogeny
whose kernel is killed by `n`. If multiplication by `n` on `A` is an isogeny and multiplication by
`n` on `B` is locally of finite type, for instance if `B` is, then the factorisation `B ⟶ A` of
`[n]` through `f` is an isogeny. -/
theorem isIsogeny_natCastFactorization (hf : IsIsogeny f.hom)
    (hA : IsIsogeny (n : End A).asHom.hom)
    [LocallyOfFiniteType (n : End B).asHom.hom.hom.hom.left] :
    IsIsogeny (natCastFactorization f hn).hom := by
  have := hf.isFinite
  have := hA.flat
  have := hA.surjective
  let g := natCastFactorization f hn
  -- The composites of `f` with `g`, as morphisms of schemes, are multiplication by `n`.
  have hA' : f.hom.hom.hom.left ≫ g.hom.hom.hom.left = (n : End A).asHom.hom.hom.hom.left := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, ← CommGrp.comp_hom, comp_natCastFactorization]
  have hB' : g.hom.hom.hom.left ≫ f.hom.hom.hom.left = (n : End B).asHom.hom.hom.hom.left := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, ← CommGrp.comp_hom, natCastFactorization_comp]
  have hB : IsFinite (n : End B).asHom.hom.hom.hom.left := by
    have hA := hA.isFinite
    have : LocallyOfFiniteType (𝟙 B.X ^ (n : ℤ)).left := by
      rwa [zpow_natCast, ← CommGrp.natCast_hom_hom_hom]
    rw [CommGrp.natCast_hom_hom_hom, ← zpow_natCast] at hA ⊢
    exact (isFinite_zpow_id_left_iff_of_isFinite_of_surjective f.hom.hom.hom n).2 hA
  have : IsFinite (g.hom.hom.hom.left ≫ f.hom.hom.hom.left) := by rwa [hB']
  have : Flat (f.hom.hom.hom.left ≫ g.hom.hom.hom.left) := by rwa [hA']
  have : Surjective (f.hom.hom.hom.left ≫ g.hom.hom.hom.left) := by rwa [hA']
  exact (isIsogeny_iff _).mpr ⟨IsFinite.of_comp _ f.hom.hom.hom.left,
    Flat.of_comp_surjective f.hom.hom.hom.left _, Surjective.of_comp f.hom.hom.hom.left _⟩

/-- **The degree of the factorisation of `[n]` through an isogeny.** Let `f : A ⟶ B` be an isogeny
of degree `m` whose kernel is killed by `n`. If multiplication by `n` on `A` is an isogeny of degree
`m * k`, then the factorisation `B ⟶ A` of `[n]` through `f` is an isogeny of degree `k`. -/
theorem isogenyOfDegree_natCastFactorization {m k : ℕ} (hf : IsogenyOfDegree f.hom m)
    (hA : IsogenyOfDegree (n : End A).asHom.hom (m * k)) :
    IsogenyOfDegree (natCastFactorization f hn).hom k := by
  have := hf.isIsogeny.isFinite
  have := hf.locallyOfFinitePresentation
  -- Local finite presentation of `[n]` descends from `A` to `B`, since `f ≫ [n] = [n] ≫ f`.
  have : LocallyOfFinitePresentation (n : End B).asHom.hom.hom.hom.left := by
    have := hA.locallyOfFinitePresentation
    have : LocallyOfFinitePresentation
        (f.hom.hom.hom.left ≫ (n : End B).asHom.hom.hom.hom.left) := by
      rw [← Over.comp_left, ← Grp.comp_hom_hom, ← CommGrp.comp_hom, ← End.natCast_asHom_comp,
        CommGrp.comp_hom, Grp.comp_hom_hom, Over.comp_left]
      infer_instance
    exact .of_comp_isFinite_flat_surjective f.hom.hom.hom.left _
  have hg := isIsogeny_natCastFactorization f hn hf.isIsogeny hA.isIsogeny
  have := hg.isFinite
  have := hg.flat
  refine ⟨hg, fun s ↦ ?_⟩
  -- Degrees multiply along `f ≫ g = [n]`, and the degree `m` of `f` is positive.
  have hm : 0 < m := hf.degree_eq s ▸ degree_pos f.hom s
  have h := degree_comp f.hom (natCastFactorization f hn).hom s
  rw [← CommGrp.comp_hom, comp_natCastFactorization, hA.degree_eq, hf.degree_eq] at h
  exact (Nat.eq_of_mul_eq_mul_left hm h).symm

end NatCastFactorization

/-! ### The factorisation dual -/

/-- The factorisation dual of a constant-degree isogeny, characterized by
`comp_factorisationDual`: the factorisation of multiplication by the degree, which kills the kernel
by Deligne's theorem. It is a homomorphism from `B` to `A`. -/
noncomputable def factorisationDual (hf : IsogenyOfDegree f.hom n) : B ⟶ A :=
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have := hf.isIsogeny.surjective
  natCastFactorization f hf.kernel_ι_pow_eq_one

/-- The factorisation dual of an isogeny of degree `n` is the factorisation of multiplication by `n`
through it. The instance hypotheses on `f` hold for every isogeny. -/
theorem factorisationDual_def [QuasiCompact f.hom.hom.hom.left]
    [Flat f.hom.hom.hom.left] [Surjective f.hom.hom.hom.left] (hf : IsogenyOfDegree f.hom n) :
    factorisationDual f hf = natCastFactorization f hf.kernel_ι_pow_eq_one :=
  (rfl)

/-- Composing `f : A ⟶ B` with its factorisation dual `B ⟶ A` is `[n]` on `A`. -/
@[reassoc (attr := simp)]
theorem comp_factorisationDual (hf : IsogenyOfDegree f.hom n) :
    f ≫ factorisationDual f hf = (n : End A).asHom := by
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have := hf.isIsogeny.surjective
  rw [factorisationDual_def, comp_natCastFactorization]

/-- A homomorphism `B ⟶ A` whose composite with `f` is `[n]` equals the factorisation dual. -/
theorem eq_factorisationDual (hf : IsogenyOfDegree f.hom n)
    (g : B ⟶ A) (hg : f ≫ g = (n : End A).asHom) :
    g = factorisationDual f hf := by
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have := hf.isIsogeny.surjective
  rw [factorisationDual_def]
  exact eq_natCastFactorization f _ g hg

/-- Composing the factorisation dual `B ⟶ A` with `f : A ⟶ B` is `[n]` on `B`. -/
@[reassoc (attr := simp)]
theorem factorisationDual_comp (hf : IsogenyOfDegree f.hom n) :
    factorisationDual f hf ≫ f = (n : End B).asHom := by
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have := hf.isIsogeny.surjective
  rw [factorisationDual_def, natCastFactorization_comp]

/-! ### Isogeny, degree and involutivity -/

/-- **The factorisation dual is an isogeny.** Let `f : A ⟶ B` be an isogeny of degree `n`. If
multiplication by `n` on `A` is an isogeny of degree `n * k`, then the factorisation dual `B ⟶ A` is
an isogeny of degree `k`. For elliptic curves, multiplication by `n` has degree `n²`, so the dual of
an isogeny of degree `n` again has degree `n`. -/
theorem isogenyOfDegree_factorisationDual (hf : IsogenyOfDegree f.hom n) {k : ℕ}
    (hA : IsogenyOfDegree (n : End A).asHom.hom (n * k)) :
    IsogenyOfDegree (factorisationDual f hf).hom k := by
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have := hf.isIsogeny.surjective
  rw [factorisationDual_def]
  exact isogenyOfDegree_natCastFactorization f _ hf hA

/-- **The factorisation dual is involutive.** If the factorisation dual of an isogeny `f` of
degree `n` is again an isogeny of degree `n`, then its own factorisation dual is `f`. -/
@[simp]
theorem factorisationDual_factorisationDual (hf : IsogenyOfDegree f.hom n)
    (hf' : IsogenyOfDegree (factorisationDual f hf).hom n) :
    factorisationDual (factorisationDual f hf) hf' = f :=
  (eq_factorisationDual _ hf' f (factorisationDual_comp f hf)).symm

/-! ### Composition and multiplication maps -/

/-- **The factorisation dual reverses composition.** For isogenies `f : A ⟶ B` of degree `m`
and `g : B ⟶ C` of degree `n`, the factorisation dual of `f ≫ g : A ⟶ C`, of degree `m * n`, is
the composite `C ⟶ B ⟶ A` of the factorisation duals of `g` and of `f`. -/
theorem factorisationDual_comp_eq_comp {C : CommGrp (Over S)} (g : B ⟶ C)
    {m : ℕ}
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
    (h : IsogenyOfDegree (m : End A).asHom.hom d) (hd : (d : ℤ) = m * k) :
    factorisationDual (m : End A).asHom h = (k : End A).asHom := by
  refine (eq_factorisationDual _ h _ ?_).symm
  rw [← End.mul_asHom, ← Int.cast_mul, mul_comm, ← hd, Int.cast_natCast]

/-! ### Base change -/

/-- **The factorisation dual commutes with base change.** For an isogeny `f` of degree `n` and a
morphism `s : T ⟶ S`, the factorisation dual of the base change of `f` along `s` is the base change
of the factorisation dual of `f`. -/
theorem pullback_mapCommGrp_map_factorisationDual {T : Scheme.{u}} (s : T ⟶ S)
    (hf : IsogenyOfDegree f.hom n) :
    (Over.pullback s).mapCommGrp.map (factorisationDual f hf) =
      factorisationDual ((Over.pullback s).mapCommGrp.map f) (hf.baseChange s) := by
  refine eq_factorisationDual _ (hf.baseChange s) _ ?_
  rw [← Functor.map_comp, comp_factorisationDual, Functor.mapCommGrp_map_natCast]

end TauCeti.GroupScheme
