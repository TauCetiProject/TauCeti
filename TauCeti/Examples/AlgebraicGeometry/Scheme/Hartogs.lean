/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Hartogs extension fails without quasi-compactness

Let `U` be an open subscheme of a scheme `X` such that at every point outside `U` the maximal ideal
of the local ring contains a weakly regular sequence of length two. If `U ⟶ X` is quasi-compact,
functions on `U` extend uniquely to `X`
(`AlgebraicGeometry.Scheme.presheaf_map_leTop_bijective_of_exists_isWeaklyRegular`). This file
shows that quasi-compactness cannot be dropped, even if `X` is affine and reduced.

Let `K` be a field and let `eₙ ∈ K^ℕ` be the point whose `n`-th coordinate is `1` and whose other
coordinates are `0`. Let `A` be the ring of pairs `(f, v)` of a polynomial `f ∈ K[x₀, x₁, …]` and a
sequence `v ∈ K^ℕ` such that `v n = f(eₙ)` for all but finitely many `n`. Polynomials map to `A` by
`f ↦ (f, (f(eₙ))ₙ)`. The sequence `(0, δₙ)` is an idempotent `ptₙ` of `A`, with `xᵢ ptₙ = δᵢₙ ptₙ`.
Let `U ⊆ Spec A` be the union of the `D(xᵢ)`.

* At a point outside `U` every `xₙ - 1` is invertible, and an element `(0, v)` of `A` is killed by a
  finite product of them. So the local ring is a localization of `K[x₀, x₁, …]`, in which
  `x₀, x₁` is a regular sequence.
* The functions `ptᵢ` on `D(xᵢ)` agree on overlaps, where they vanish, and glue to a function on
  `U`. An extension `(f, v)` of it to `Spec A` would have `f = 0` and `v n = 1` for every `n`,
  which is not an element of `A`.

## Main result

* `TauCeti.HartogsExample.exists_not_surjective_presheaf_map_leTop`: there are a reduced affine
  scheme `X` and an open `U` with a weakly regular sequence of length two in the maximal ideal of
  the local ring at every point outside `U`, such that not every function on `U` extends to `X`.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial RingTheory.Sequence
  TopologicalSpace

namespace TauCeti.HartogsExample

variable {K : Type u} [Field K]

variable (K) in
/-- The ring of pairs `(f, v)` of a polynomial `f ∈ K[x₀, x₁, …]` and a sequence `v` in `K` such
that `v n = f(eₙ)` for all but finitely many `n`. -/
private def A : Subalgebra K (MvPolynomial ℕ K × (ℕ → K)) where
  carrier := {a | {n | a.2 n ≠ eval (Pi.single n 1) a.1}.Finite}
  mul_mem' {a b} ha hb := (ha.union hb).subset fun n hn ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])
  add_mem' {a b} ha hb := (ha.union hb).subset fun n hn ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])
  algebraMap_mem' c := by simp

/-- The ring homomorphism `f ↦ (f, (f(eₙ))ₙ)` from polynomials to `A K`. -/
private noncomputable def ofPoly : MvPolynomial ℕ K →+* A K :=
  ((RingHom.id _).prod (RingHom.pi fun n ↦ eval (Pi.single n 1))).codRestrict (A K) fun f ↦ by
    -- unfold membership in `A K`: the exceptional set is `{n | f(eₙ) ≠ f(eₙ)}`
    change Set.Finite {n | eval (Pi.single n 1) f ≠ eval (Pi.single n 1) f}
    simp

/-- The idempotent `(0, δₙ)` of `A K`. -/
private noncomputable def pt (n : ℕ) : A K := ⟨(0, Pi.single n 1), by
  refine (Set.finite_singleton n).subset fun m hm ↦ ?_
  by_contra h
  simp_all⟩

@[simp]
private lemma fst_ofPoly (f : MvPolynomial ℕ K) : (ofPoly f : A K).val.1 = f := rfl

private lemma ofPoly_X_mul_pt (i n : ℕ) :
    ofPoly (X i) * pt n = (if i = n then pt n else 0 : A K) := by
  ext : 1
  refine Prod.ext (by split_ifs <;> simp [ofPoly, pt]) (funext fun m ↦ ?_)
  by_cases hm : m = n <;> split_ifs <;> simp_all [ofPoly, pt, Pi.single_apply]

/-- An element `(0, v)` of `A K` is killed by a finite product of the `xₙ - 1`. -/
private lemma exists_ofPoly_prod_mul_eq_zero {a : A K} (ha : a.val.1 = 0) :
    ∃ s : Finset ℕ, ofPoly (∏ n ∈ s, (X n - 1)) * a = 0 := by
  have hfin : {n | a.val.2 n ≠ 0}.Finite := by
    have : {n | a.val.2 n ≠ eval (Pi.single n 1) a.val.1}.Finite := a.property
    simpa [ha] using this
  refine ⟨hfin.toFinset, ?_⟩
  ext : 1
  refine Prod.ext (by simp [ha]) (funext fun m ↦ ?_)
  by_cases hm : a.val.2 m = 0
  · simp [hm]
  · have : eval (Pi.single m (1 : K)) (∏ n ∈ hfin.toFinset, (X n - 1)) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (i := m) (by simpa using hm) (by simp)
    exact mul_eq_zero_of_left this _

/-- At a prime of `A K` containing every `xᵢ`, the local ring is a localization of the polynomial
ring, so `x₀, x₁` is weakly regular in it. -/
private lemma isWeaklyRegular_of_forall_ofPoly_X_mem (p : Ideal (A K)) [p.IsPrime]
    (hp : ∀ i, ofPoly (X i) ∈ p) (S : Type*) [CommRing S] [Algebra (A K) S]
    [IsLocalization.AtPrime S p] :
    IsWeaklyRegular S
      [algebraMap (A K) S (ofPoly (X 0)), algebraMap (A K) S (ofPoly (X 1))] := by
  -- `(f, v)` and the image of `f` agree in `S`, as every `xₙ - 1` is invertible there
  have key (r : A K) : algebraMap (A K) S r = algebraMap (A K) S (ofPoly r.val.1) := by
    obtain ⟨s, hs⟩ := exists_ofPoly_prod_mul_eq_zero (a := r - ofPoly r.val.1) (by simp)
    rw [← sub_eq_zero, ← map_sub]
    refine (IsLocalization.map_eq_zero_iff p.primeCompl S _).2 ⟨⟨_, fun hmem ↦ ?_⟩, hs⟩
    rw [map_prod] at hmem
    obtain ⟨n, -, hn⟩ := (Ideal.IsPrime.prod_mem_iff (hp := inferInstance)).1 hmem
    rw [map_sub, map_one] at hn
    exact (Ideal.ne_top_iff_one p).1 Ideal.IsPrime.ne_top' (by simpa using sub_mem (hp n) hn)
  let := ((algebraMap (A K) S).comp ofPoly).toAlgebra
  have hunit (f : MvPolynomial ℕ K) : IsUnit (algebraMap (A K) S (ofPoly f)) ↔ ofPoly f ∉ p :=
    IsLocalization.AtPrime.isUnit_to_map_iff S p _
  have : IsLocalization (p.comap ofPoly).primeCompl S := by
    refine ⟨fun f ↦ (hunit _).2 f.property, fun z ↦ ?_, fun {f g} hfg ↦ ?_⟩
    · obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.primeCompl z
      refine ⟨⟨r.val.1, s.val.val.1, (hunit _).1 ?_⟩, ?_⟩
      · rw [← key]
        exact IsLocalization.map_units S s
      · rw [key, key r] at hrs
        exact hrs
    · obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := p.primeCompl) hfg
      refine ⟨⟨c.val.val.1, (hunit _).1 ?_⟩,
        by simpa using congrArg (fun a : A K ↦ a.val.1) hc⟩
      rw [← key]
      exact IsLocalization.map_units S c
  have := IsLocalization.flat S (p.comap ofPoly).primeCompl
  exact (MvPolynomial.isWeaklyRegular_map_X (R := K) [0, 1] (by simp)).of_flat (S := S)

variable (K) in
/-- The scheme `Spec A`. -/
private noncomputable abbrev specA : Scheme.{u} := Spec (.of (A K))

/-- An element of `A K` as a function on `Spec A`. -/
private noncomputable abbrev toΓ : A K →+* Γ(specA K, ⊤) :=
  (Scheme.ΓSpecIso (.of (A K))).inv.hom

variable (K) in
/-- The open subset of `Spec A` where some `xᵢ` is invertible. -/
private noncomputable abbrev U : (specA K).Opens :=
  ⨆ i : ℕ, (specA K).basicOpen (toΓ (ofPoly (X i)))

variable (K) in
/-- The functions `ptᵢ` on `D(xᵢ)` glue to a function on `U`. -/
private lemma exists_presheaf_map_eq_pt : ∃ s : Γ(specA K, U K), ∀ i : ℕ,
    (specA K).presheaf.map (homOfLE (le_iSup
      (fun i : ℕ ↦ (specA K).basicOpen (toΓ (ofPoly (X i)))) i)).op s =
      (specA K).presheaf.map (homOfLE le_top).op (toΓ (pt i)) := by
  let x (i : ℕ) : Γ(specA K, ⊤) := toΓ (ofPoly (X i))
  -- `ptⱼ` vanishes on `D(xᵢ)` for `i ≠ j`
  have hz {i j : ℕ} (hij : i ≠ j) {V : (specA K).Opens} (hV : V ≤ (specA K).basicOpen (x i)) :
      (specA K).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (toΓ (pt j)) = 0 := by
    have hu : IsUnit ((specA K).presheaf.map
        (homOfLE (le_top : (specA K).basicOpen (x i) ≤ ⊤)).op (x i)) :=
      RingedSpace.isUnit_res_basicOpen _ (x i)
    rw [← homOfLE_comp hV le_top, op_comp, Functor.map_comp, CommRingCat.comp_apply]
    refine (congrArg _ (hu.mul_right_eq_zero.1 ?_)).trans (map_zero _)
    rw [← map_mul, ← map_mul, ofPoly_X_mul_pt, ite_eq_right hij, map_zero, map_zero]
  obtain ⟨s, hs, -⟩ := (specA K).sheaf.existsUnique_gluing (fun i ↦ (specA K).basicOpen (x i))
    (fun i ↦ (specA K).presheaf.map (homOfLE le_top).op (toΓ (pt i))) fun i j ↦ by
      obtain rfl | hij := eq_or_ne i j
      · rfl
      · -- compatibility on `D(xᵢ) ∩ D(xⱼ)`, in terms of `homOfLE`
        change (specA K).presheaf.map (homOfLE inf_le_left).op _ =
          (specA K).presheaf.map (homOfLE inf_le_right).op _
        simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        rw [hz hij.symm inf_le_right, hz hij inf_le_left]
  exact ⟨s, hs⟩

variable (K) in
private lemma not_surjective_presheaf_map_leTop :
    ¬ Function.Surjective ((specA K).presheaf.map (U K).leTop.op) := by
  intro hsurj
  have hγ : Function.Bijective (toΓ (K := K)) :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (A K))).inv
  obtain ⟨s, hs⟩ := exists_presheaf_map_eq_pt K
  obtain ⟨t, rfl⟩ := hsurj s
  obtain ⟨r, rfl⟩ := hγ.2 t
  have hr (i : ℕ) : r.val.1 = 0 ∧ r.val.2 i = 1 := by
    have h := hs i
    rw [← CommRingCat.comp_apply, ← Functor.map_comp] at h
    have := (isAffineOpen_top (specA K)).isLocalization_basicOpen (toΓ (ofPoly (X i)))
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      IsLocalization.exists_of_eq (M := .powers (toΓ (ofPoly (X i)))) h
    have hn : (ofPoly (X i) ^ n * r : A K) = ofPoly (X i) ^ n * pt i := hγ.1 (by
      simpa only [map_mul, map_pow] using hn)
    have h₁ := congrArg (fun a : A K ↦ a.val.1) hn
    have h₂ := congrArg (fun a : A K ↦ a.val.2 i) hn
    constructor
    · simpa [pt] using h₁
    · simpa [pt, ofPoly] using h₂
  have hfin : {n | r.val.2 n ≠ eval (Pi.single n 1) r.val.1}.Finite := r.property
  refine Set.infinite_univ (hfin.subset fun n _ ↦ ?_)
  simp [(hr n).1, (hr n).2]

/-- **Hartogs extension fails without quasi-compactness.** There are a reduced affine scheme `X` and
an open `U` of `X` such that at every point outside `U` the maximal ideal of the local ring contains
a weakly regular sequence of length two, but not every function on `U` extends to `X`. -/
theorem exists_not_surjective_presheaf_map_leTop :
    ∃ (X : Scheme.{u}) (U : X.Opens), IsAffine X ∧ IsReduced X ∧
      (∀ x ∉ U, ∃ a ∈ maximalIdeal (X.presheaf.stalk x),
        ∃ b ∈ maximalIdeal (X.presheaf.stalk x), IsWeaklyRegular (X.presheaf.stalk x) [a, b]) ∧
      ¬ Function.Surjective (X.presheaf.map U.leTop.op) := by
  obtain ⟨K, ⟨_⟩⟩ : ∃ K : Type u, Nonempty (Field K) := ⟨ULift.{u} ℚ, ⟨inferInstance⟩⟩
  have : _root_.IsReduced (A K) := isReduced_of_injective (A K).val Subtype.val_injective
  have : _root_.IsReduced (CommRingCat.of (A K)) := this
  refine ⟨specA K, U K, inferInstance, inferInstance, fun p hp ↦ ?_,
    not_surjective_presheaf_map_leTop K⟩
  let R : CommRingCat.{u} := .of (A K)
  have : p.asIdeal.IsPrime := p.isPrime
  have hp (i : ℕ) : ofPoly (X i) ∈ p.asIdeal := by
    by_contra h
    refine hp (Opens.mem_iSup.2 ⟨i, ?_⟩)
    exact (congrArg (p ∈ ·) (basicOpen_eq_of_affine (R := R) (ofPoly (X i)))).mpr h
  let : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hm (i : ℕ) : algebraMap R ((Spec R).presheaf.stalk p) (ofPoly (X i)) ∈
      maximalIdeal ((Spec R).presheaf.stalk p) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal _).2 (hp i)
  exact ⟨_, hm 0, _, hm 1, isWeaklyRegular_of_forall_ofPoly_X_mem p.asIdeal hp _⟩

end TauCeti.HartogsExample
