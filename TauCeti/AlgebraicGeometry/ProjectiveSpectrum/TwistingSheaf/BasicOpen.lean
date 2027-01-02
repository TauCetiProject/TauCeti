/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-!
# Sections of twisting sheaves over standard opens

Let `f` be a homogeneous element of positive degree `d` of an `ℕ`-graded commutative ring `A`.
This file computes the sections of the twisting sheaf `𝒪(n)` over the standard open `D₊(f)`:
every section is a fraction `r / fᵏ` with `r` homogeneous of degree `k * d + n`
(`AlgebraicGeometry.Proj.twistingSheaf.exists_eq_const_basicOpen`), and two fractions agree on
`D₊(f)` exactly when they agree in the localization `A_f`
(`AlgebraicGeometry.Proj.twistingSheaf.const_eq_const_iff`). Together these identify
`Γ(D₊(f), 𝒪(n))` with the degree-`n` part of the `ℤ`-graded ring `A_f`. As `D₊(f) ∩ D₊(g)` is the
standard open `D₊(f g)`, they are the key input for describing the restriction maps between
standard opens as localizations, and hence for proving that `𝒪(n)` is quasi-coherent.

For `n = 0`, Mathlib obtains `Γ(D₊(f), 𝒪) = A_{(f)}` from the isomorphism
`D₊(f) ≅ Spec A_{(f)}` (`AlgebraicGeometry.Proj.basicOpenIsoSpec`). Here we argue directly with
local fractions, which works for every twist `n`, including those not divisible by `d`. The
proofs follow Mathlib's computation of the sections of the structure sheaf of `Spec` over basic
opens (`AlgebraicGeometry.StructureSheaf.toBasicOpenₗ_injective`,
`AlgebraicGeometry.StructureSheaf.exists_le_iSup_basicOpen_and_smul_eq_smul_and_eq_const` and
`AlgebraicGeometry.StructureSheaf.toBasicOpenₗ_surjective` in
`Mathlib/AlgebraicGeometry/StructureSheaf.lean`): the fractions describing a section near the
points of the quasi-compact open `D₊(f)` are brought to a common form over a finite subcover, and
are then glued by `ProjectiveSpectrum.exists_mul_eq_pow_mul`, which writes a power of `f` as a
combination of their denominators through the homogeneous Nullstellensatz.

## Main results

* `AlgebraicGeometry.Proj.twistingSheaf.const_eq_zero_iff`: a fraction `r / s` vanishes on a
  standard open `D₊(g)` iff `r` is killed by a power of `g`.
* `AlgebraicGeometry.Proj.twistingSheaf.toTwistingSheaf_top_eq_zero_iff`: a homogeneous element
  gives zero as a global section iff powers of the elements defining a standard open cover
  kill it, provided those elements belong to the irrelevant ideal.
* `AlgebraicGeometry.Proj.twistingSheaf.const_eq_const_iff`: two fractions agree on `D₊(g)` iff
  they agree in `A_g`.
* `AlgebraicGeometry.Proj.twistingSheaf.exists_pow_mul_sub_eq_zero_of_eq_const`: two fractions
  describing one section on `D₊(a)` and on `D₊(b)` agree in `A_{ab}`.
* `AlgebraicGeometry.Proj.twistingSheaf.exists_eq_const_basicOpen`: every section of `𝒪(n)` over
  `D₊(f)` is a fraction `r / fᵏ`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.11.
* [Stacks, Lemma 27.10.3 (01MM)](https://stacks.math.columbia.edu/tag/01MM)
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Proj.twistingSheaf

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {n : ℤ} {U : (Proj 𝒜).Opens}

variable {g : A}

/-- **Fractions vanishing on a standard open.** For `g` in the irrelevant ideal, for instance
homogeneous of positive degree, the section `r / s` of `𝒪(n)` vanishes on `D₊(g)` iff `r` is
killed by a power of `g`, that is iff `r / s` vanishes in the localization `A_g`. -/
theorem const_eq_zero_iff (hg : g ∈ HomogeneousIdeal.irrelevant 𝒜) {i j : ℕ}
    (h : (j : ℤ) = i + n) {r s : A} (hr : r ∈ 𝒜 j) (hs : s ∈ 𝒜 i)
    (hU : basicOpen 𝒜 g ≤ basicOpen 𝒜 s) :
    const h r s hr hs _ hU = 0 ↔ ∃ N, g ^ N * r = 0 := by
  refine ⟨fun h0 ↦ ProjectiveSpectrum.exists_pow_mul_eq_zero hg hr fun x hx ↦ ?_,
    fun ⟨N, hN⟩ ↦ ext fun x ↦ ?_⟩
  · have e := (const_apply ..).symm.trans (congr(($h0).val ⟨x, hx⟩).trans (zero_apply _))
    rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_zero_iff] at e
    obtain ⟨⟨c, hc⟩, hcr⟩ := e
    exact ⟨c, hc, hcr⟩
  · refine (const_apply ..).trans (Eq.trans ?_ (zero_apply x).symm)
    rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨g ^ N, fun hgN ↦ x.property (x.val.isPrime.mem_of_pow_mem N hgN)⟩, hN⟩

/-- For a cover by standard opens of elements of the irrelevant ideal (for instance, homogeneous
elements of positive degree), a form gives the zero section of the twist iff it is killed by a
power of each of these elements. -/
theorem toTwistingSheaf_top_eq_zero_iff {ι : Type*} (a : ι → A)
    (ha : ∀ i, a i ∈ HomogeneousIdeal.irrelevant 𝒜) (hcover : ⨆ i, basicOpen 𝒜 (a i) = ⊤)
    {d : ℕ} (r : 𝒜 d) :
    toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r = 0 ↔ ∀ i, ∃ N : ℕ, a i ^ N * r.val = 0 := by
  have hchart (i : ι) : toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) (basicOpen 𝒜 (a i)) r = 0 ↔
      ∃ N : ℕ, a i ^ N * r.val = 0 := by
    rw [toTwistingSheaf_eq_const]
    exact const_eq_zero_iff (ha i) ..
  refine ⟨fun h i ↦ (hchart i).mp ?_, fun h ↦ ?_⟩
  · have h' := congrArg ((twistingSheaf 𝒜 (d : ℤ)).presheaf.map
      (homOfLE (le_top (a := basicOpen 𝒜 (a i)))).op) h
    simpa only [res_toTwistingSheaf, map_zero] using h'
  · let M := twistingSheaf 𝒜 (d : ℤ)
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
      (fun i ↦ basicOpen 𝒜 (a i)) ⊤ (fun _ ↦ homOfLE le_top) hcover.ge _ _ fun i ↦ ?_
    -- The underlying additive sheaf has the same restriction maps as `M.presheaf`.
    change M.presheaf.map (homOfLE (le_top (a := basicOpen 𝒜 (a i)))).op _ =
      M.presheaf.map _ 0
    rw [res_toTwistingSheaf, map_zero]
    exact (hchart i).mpr (h i)

/-- **Equality of fractions on a standard open.** For `g` in the irrelevant ideal, for instance
homogeneous of positive degree, the sections `r / s` and `r' / s'` of `𝒪(n)` agree on `D₊(g)` iff
`s' * r - s * r'` is killed by a power of `g`, that is iff `r / s = r' / s'` in the localization
`A_g`. -/
theorem const_eq_const_iff (hg : g ∈ HomogeneousIdeal.irrelevant 𝒜) {i j i' j' : ℕ}
    (h : (j : ℤ) = i + n) (h' : (j' : ℤ) = i' + n) {r s r' s' : A} (hr : r ∈ 𝒜 j)
    (hs : s ∈ 𝒜 i) (hr' : r' ∈ 𝒜 j') (hs' : s' ∈ 𝒜 i') (hU : basicOpen 𝒜 g ≤ basicOpen 𝒜 s)
    (hU' : basicOpen 𝒜 g ≤ basicOpen 𝒜 s') :
    const h r s hr hs _ hU = const h' r' s' hr' hs' _ hU' ↔ ∃ N, g ^ N * (s' * r - s * r') = 0 := by
  rw [← sub_eq_zero, const_sub_const, const_eq_zero_iff hg]

/-- **Two fractions describing one section agree on the overlap.** If a section of `𝒪(n)` over
`U` is the fraction `r / t` on `D₊(a)` and the fraction `r' / t'` on `D₊(b)`, for homogeneous `a`
and `b` with `a * b` of positive degree, then `(a * b)ᴺ * (t' * r - t * r') = 0` for some `N`: both
fractions are the restriction of the section to `D₊(a * b)`, and `const_eq_const_iff` applies. -/
theorem exists_pow_mul_sub_eq_zero_of_eq_const {s : Γ(twistingSheaf 𝒜 n, U)} {a b : A}
    {da db : ℕ} (ha : a ∈ 𝒜 da) (hb : b ∈ 𝒜 db) (hab : 0 < da + db) {i j i' j' : ℕ}
    (h : (j : ℤ) = i + n) (h' : (j' : ℤ) = i' + n) {r t r' t' : A} (hr : r ∈ 𝒜 j) (ht : t ∈ 𝒜 i)
    (hr' : r' ∈ 𝒜 j') (ht' : t' ∈ 𝒜 i') (hUa : basicOpen 𝒜 a ≤ basicOpen 𝒜 t)
    (hUb : basicOpen 𝒜 b ≤ basicOpen 𝒜 t') (ia : basicOpen 𝒜 a ⟶ U) (ib : basicOpen 𝒜 b ⟶ U)
    (Ha : (twistingSheaf 𝒜 n).presheaf.map ia.op s = const h r t hr ht _ hUa)
    (Hb : (twistingSheaf 𝒜 n).presheaf.map ib.op s = const h' r' t' hr' ht' _ hUb) :
    ∃ N, (a * b) ^ N * (t' * r - t * r') = 0 := by
  have hle := (basicOpen_mul 𝒜 a b).le
  let ja : basicOpen 𝒜 (a * b) ⟶ basicOpen 𝒜 a := homOfLE (hle.trans inf_le_left)
  let jb : basicOpen 𝒜 (a * b) ⟶ basicOpen 𝒜 b := homOfLE (hle.trans inf_le_right)
  -- restricted to `D₊(ab)`, both descriptions of `s` are the restriction of `s`: by `res_apply`,
  -- their values at `y` are the values of `s` at `ia (ja y)` and `ib (jb y)`, the point `y` of `U`
  have e : (twistingSheaf 𝒜 n).presheaf.map ja.op ((twistingSheaf 𝒜 n).presheaf.map ia.op s) =
      (twistingSheaf 𝒜 n).presheaf.map jb.op ((twistingSheaf 𝒜 n).presheaf.map ib.op s) :=
    ext fun y ↦ by simp only [res_apply]; congr 1
  rw [Ha, Hb, res_const, res_const] at e
  exact (const_eq_const_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hab
    (SetLike.mul_mem_graded ha hb)) ..).mp e

/-- **Sections of `𝒪(n)` over a standard open.** For `f` homogeneous of positive degree `d`,
every section of `𝒪(n)` over `D₊(f)` is a fraction `r / fᵏ` with `r` homogeneous of degree
`k * d + n`. -/
theorem exists_eq_const_basicOpen {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (s : Γ(twistingSheaf 𝒜 n, basicOpen 𝒜 f)) :
    ∃ (k j : ℕ) (h : (j : ℤ) = (k * d : ℕ) + n) (r : A) (hr : r ∈ 𝒜 j),
      s = const h r (f ^ k) hr (by simpa [mul_comm] using SetLike.pow_mem_graded k hf)
        (basicOpen 𝒜 f) (fun x hx ↦ fun hfk ↦ hx (x.isPrime.mem_of_pow_mem k hfk)) := by
  -- near each point `x` of `D₊(f)`, the section `s` is a fraction `r x / g x` on `D₊(g x)`
  choose i j h r g hr hg iU hi hxg H using
    fun x : basicOpen 𝒜 f ↦ locally_const_basicOpen s x.val x.property
  -- on `D₊(g x * g y)`, the fractions `r x / g x` and `r y / g y` agree
  have hN (x y : basicOpen 𝒜 f) : ∃ N, (g x * g y) ^ N * (g y * r x - g x * r y) = 0 :=
    exists_pow_mul_sub_eq_zero_of_eq_const (hg x) (hg y) (by have := hi x; omega) (h x) (h y)
      (hr x) (hg x) (hr y) (hg y) le_rfl le_rfl (iU x) (iU y) (H x) (H y)
  choose N hN using hN
  -- finitely many `D₊(g x)` cover `D₊(f)`; over them, normalize to a common exponent `M`
  obtain ⟨t, ht⟩ := (isAffineOpen_basicOpen 𝒜 f hf hd).isCompact.elim_finite_subcover
    (fun x ↦ (basicOpen 𝒜 (g x) : Set (Proj 𝒜))) (fun _ ↦ (basicOpen 𝒜 _).is_open')
    (fun x hx ↦ Set.mem_iUnion_of_mem ⟨x, hx⟩ (hxg _))
  have hcover (y : basicOpen 𝒜 f) : ∃ x : t, y.val ∈ basicOpen 𝒜 (g x) := by
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht y.property)
    exact ⟨⟨x, hxt⟩, hyx⟩
  let M := (t ×ˢ t).sup fun p ↦ N p.1 p.2
  have hnorm (x z : t) :
      g x ^ (M + 1) * (g z ^ M * r z) = g z ^ (M + 1) * (g x ^ M * r x) := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le
      ((t ×ˢ t).le_sup (f := fun p ↦ N p.1 p.2) (b := ⟨z, x⟩) (by simp))
    rw [show M = N z x + c from hc]
    linear_combination (g z * g x) ^ c * hN z x
  -- the normalized fractions `(g x ^ M * r x) / g x ^ (M + 1)` glue to a fraction `R / fᵏ`
  obtain ⟨k, J, hJ, R, hR, hgR⟩ := ProjectiveSpectrum.exists_mul_eq_pow_mul (n := n) hf hd (ι := t)
    (i := fun x ↦ (M + 1) * i x) (j := fun x ↦ M * i x + j x)
    (fun x ↦ by push_cast; rw [h x]; ring)
    (fun x ↦ by simpa using SetLike.mul_mem_graded (SetLike.pow_mem_graded M (hg x)) (hr x))
    (fun x ↦ by simpa using SetLike.pow_mem_graded (M + 1) (hg x))
    (fun y hfy ↦ (hcover ⟨y, hfy⟩).imp fun x hx hgx ↦ hx (y.isPrime.mem_of_pow_mem _ hgx))
    hnorm
  refine ⟨k, J, hJ, R, hR, ext fun y ↦ ?_⟩
  obtain ⟨x, hyx⟩ := hcover y
  -- both values are fractions in the localization at `y`, by `res_apply` and `const_apply`
  have e := res_apply (iU x) s ⟨y.val, hyx⟩
  rw [H x, const_apply] at e
  refine e.symm.trans (Eq.trans ?_ (const_apply hJ R (f ^ k) hR _ _ y).symm)
  refine Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2
    ⟨⟨g x ^ M, fun hgM ↦ hyx (y.val.isPrime.mem_of_pow_mem M hgM)⟩, ?_⟩)
  linear_combination (hgR x).symm

end AlgebraicGeometry.Proj.twistingSheaf
