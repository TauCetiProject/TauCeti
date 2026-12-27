/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Bounded and exact spherical loci of `GL_n` over Witt vectors

Let `k` be a commutative ring, `p` a prime, `r` a natural number, so that `σ = φ ^ r` is a power
of the Witt vector Frobenius, `b ∈ GL_n(W(k)[1/p])` and `μ : Fin n → ℤ` a cocharacter of the
diagonal torus. For a perfect `k`-algebra `S` of characteristic `p` and a `W(S)`-lattice `Λ` in
`W(S)[1/p]ⁿ` (a point of the Witt vector affine Grassmannian `Gr(S)`), write `bσ(Λ)` for the
lattice obtained by base changing `Λ` along `σ` and then translating by the image of `b`.

The bounded spherical locus `X_{≤μ}(b)` consists of the `Λ` such that the relative position
`Inv(Λ, bσ(Λ))` at every perfect field point of `S` is majorized by `μ` (for dominant cocharacters
this is the dominance order, which is the closure order on spherical Schubert cells); the exact
spherical locus `X_μ(b)` consists of those `Λ` for which this relative position is exactly `μ` up to
reordering of the entries. Both are subfunctors of the Witt vector affine Grassmannian, restricted
to the category of perfect `k`-algebras of characteristic `p`.

## Main definitions

* `TauCeti.ADLV.wittFrobeniusGL`: the Frobenius power `σ` acting entrywise on
  `GL_ι(W(A)[1/p])`, for a finite type `ι`.
* `TauCeti.ADLV.wittFrobeniusTwist`: the lattice `bσ(Λ)`.
* `TauCeti.ADLV.wittMapGL`: base change of `b ∈ GL_ι(W(k)[1/p])` to `GL_ι(W(S)[1/p])`.
* `TauCeti.ADLV.wittFrobeniusTwistHom`: the endomorphism `Λ ↦ bσ(Λ)` of the affine Grassmannian.
* `TauCeti.ADLV.wittTranslateHom`: the translation `Λ ↦ h Λ` of the affine Grassmannian.
* `TauCeti.ADLV.wittBoundedSphericalLocus`: the bounded locus `X_{≤μ}(b)`.
* `TauCeti.ADLV.wittSphericalLocus`: the exact locus `X_μ(b)`.

## Main results

* `TauCeti.ADLV.wittSphericalLocus_le_wittBoundedSphericalLocus`: `X_μ(b) ⊆ X_{≤μ}(b)`.
* `TauCeti.ADLV.wittBoundedSphericalLocus_mono`: `X_{≤μ}(b) ⊆ X_{≤μ'}(b)` when `μ` is
  majorized by `μ'`.
* `TauCeti.ADLV.exists_perm_of_mem_wittSphericalLocus`: over a nonzero ring, `X_μ(b)` and `X_ν(b)`
  meet only if `μ` is a permutation of `ν`.
* `TauCeti.ADLV.exists_ideal_map_mem_wittBoundedSphericalLocus_iff`: `X_{≤μ}(b)` is closed in
  the affine Grassmannian: membership of the base change of a point along `S → T` is cut out by an
  ideal of `S`.
* `TauCeti.ADLV.exists_ideal_map_mem_wittSphericalLocus_iff`: `X_μ(b)` is open in `X_{≤μ}(b)`:
  inside the bounded locus it is cut out by the non-vanishing of an ideal of `S`; together with
  the previous result this makes `X_μ(b)` locally closed.
* `TauCeti.ADLV.wittBoundedSphericalLocus_obj_field_eq_biUnion`: on perfect field points,
  `X_{≤μ}(b)` is the union of the `X_ν(b)` over the `ν` majorized by `μ`.
* `TauCeti.ADLV.smul_standard_mem_wittSphericalLocus_iff`: on perfect field points, the lattice
  `g Λ₀` lies in `X_μ(b)` if and only if the coset of `g` is an affine Deligne–Lusztig point
  `g⁻¹ b σ(g) ∈ K p^μ K`, comparing with `TauCeti.ADLV.affineDeligneLusztigPoints`.
* `TauCeti.ADLV.smul_mem_wittSphericalLocus_twistedConj_iff`: changing `b` within its
  `σ`-conjugacy class translates the loci.
* `TauCeti.ADLV.wittFrobeniusTwist_wittFrobeniusTwist`: the composition of two Frobenius twists.
* `TauCeti.ADLV.wittFrobeniusTwist_bijective`: over a perfect ring with `p = 0`, the Frobenius
  twist is a bijection on lattices, so `TauCeti.ADLV.wittFrobeniusTwistHom` is an isomorphism.
* `TauCeti.ADLV.hasWittRelativePositionLE_wittFrobeniusTwist_iff`: it preserves the bounds on
  relative positions.

## Examples

* `TauCeti.ADLV.wittSphericalLocus_obj_eq_univ_of_subsingleton`: over the zero ring each locus is
  the full (singleton) set of lattices.
* `TauCeti.ADLV.wittBoundedSphericalLocus_eq_wittSphericalLocus_of_subsingleton`: for `n ≤ 1`,
  the case of the torus `G_m`, the bounded and exact loci agree.
* `TauCeti.ADLV.exists_det_wittMapGL_eq_of_mem_wittBoundedSphericalLocus`: a perfect field point
  of `X_{≤μ}(b)` forces `det b ∈ W(K)ˣ p^{Σ μ}`; for `n = 1`, `μ = 0` and `b = p` the loci therefore
  have no perfect field points.
* `TauCeti.ADLV.standard_mem_wittBoundedSphericalLocus_diagGL_iff` and
  `TauCeti.ADLV.standard_mem_wittSphericalLocus_diagGL_iff`: for `b = p^ν` diagonal and
  `S` nonzero the standard lattice lies in `X_{≤μ}(b)` exactly when `ν` is majorized by `μ`, and in
  `X_μ(b)` exactly when `ν` is a permutation of `μ`. For `GL_2`, `b = 1` and `μ = (1, -1)` the
  standard lattice lies in `X_0(1) ⊆ X_{≤μ}(1)` but not in `X_μ(1)`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.1 and Lemma 1.22.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), Definition 1.1.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section FrobeniusTwist

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Type*} [CommRing A] [CommRing A']
  [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]
  [FaithfulSMul (WittVector p A') (Localization.Away (p : WittVector p A'))]

variable (p) in
/-- The `r`-th power `σ = φ ^ r` of the Witt vector Frobenius, acting entrywise on
`GL_ι(W(A)[1/p])`. -/
noncomputable def wittFrobeniusGL (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) (A : Type*)
    [CommRing A] :
    GL ι (Localization.Away (p : 𝕎 A)) →* GL ι (Localization.Away (p : 𝕎 A)) :=
  GeneralLinearGroup.map
    (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r))

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The entries of `σ(g)` are the images of the entries of `g` under `φ ^ r`. -/
@[simp]
theorem wittFrobeniusGL_apply (r : ℕ) (g : GL ι (Localization.Away (p : 𝕎 A)))
    (i j : ι) : wittFrobeniusGL p ι r A g i j =
      Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) (g i j) :=
  GeneralLinearGroup.map_apply _ _ _ _

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The Frobenius `σ` commutes with the determinant. -/
theorem det_wittFrobeniusGL (r : ℕ) (g : GL ι (Localization.Away (p : 𝕎 A))) :
    GeneralLinearGroup.det (wittFrobeniusGL p ι r A g) =
      Units.map (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) : _ →* _) (GeneralLinearGroup.det g) :=
  GeneralLinearGroup.map_det _ _

/-- The lattice `bσ(Λ)`: the base change of `Λ` along `σ = φ ^ r`, translated by `b`. -/
noncomputable def wittFrobeniusTwist (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A)) :=
  b • Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r)

/-- Unfolds `TauCeti.ADLV.wittFrobeniusTwist`. -/
theorem wittFrobeniusTwist_def (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b Λ =
      b • Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) :=
  (rfl)

/-- The Frobenius twist is semilinear: `bσ(g Λ) = b σ(g) σ(Λ)`. -/
theorem wittFrobeniusTwist_smul (r : ℕ) (b g : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b (g • Λ) = (b * wittFrobeniusGL p ι r A g) •
      Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) := by
  rw [wittFrobeniusTwist, awayNatCastBaseChange_GL_smul, mul_smul, wittFrobeniusGL]

/-- On the lattice `g Λ₀` the Frobenius twist is `bσ(g Λ₀) = b σ(g) Λ₀`. -/
theorem wittFrobeniusTwist_smul_standard (r : ℕ)
    (b g : GL ι (Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b (g • standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) =
      (b * wittFrobeniusGL p ι r A g) •
        standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι := by
  rw [wittFrobeniusTwist_smul, awayNatCastBaseChange_standard]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The Frobenius `σ` preserves the integral subgroup `GL_ι(W(A))` of `GL_ι(W(A)[1/p])`. -/
theorem mapsTo_wittFrobeniusGL_range {r : ℕ} : Set.MapsTo (wittFrobeniusGL p ι r A)
    (GeneralLinearGroup.map (n := ι) (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)))).range
    (GeneralLinearGroup.map (n := ι)
      (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)))).range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨GeneralLinearGroup.map ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) x, ?_⟩
  ext i j
  simp

/-- Replacing `b` by `h b σ(h')⁻¹` and `Λ` by `h' Λ` translates `bσ(Λ)` by `h`. For `h' = h` this
is the effect of `σ`-conjugation. -/
theorem wittFrobeniusTwist_twistedConj_smul (r : ℕ)
    (b h h' : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r (h * b * (wittFrobeniusGL p ι r A h')⁻¹) (h' • Λ) =
      h • wittFrobeniusTwist r b Λ := by
  rw [wittFrobeniusTwist_smul, inv_mul_cancel_right, mul_smul, wittFrobeniusTwist]

/-- The Frobenius twist commutes with base change along `W(f)` for a ring map `f : A → A'`. -/
theorem awayNatCastBaseChange_wittFrobeniusTwist (r : ℕ) (f : A →+* A')
    (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    (wittFrobeniusTwist r b Λ).awayNatCastBaseChange (WittVector.map f) =
      wittFrobeniusTwist r
        (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map f)) b)
        (Λ.awayNatCastBaseChange (WittVector.map f)) := by
  rw [wittFrobeniusTwist, wittFrobeniusTwist, awayNatCastBaseChange_GL_smul,
    ← awayNatCastBaseChange_comp, ← awayNatCastBaseChange_comp, WittVector.map_comp_frobenius_pow]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The zeroth power of the Frobenius acts trivially on `GL_ι(W(A)[1/p])`. -/
@[simp]
theorem wittFrobeniusGL_zero : wittFrobeniusGL p ι 0 A = MonoidHom.id _ := by
  ext g i j
  simp [RingHom.one_def, Localization.awayNatCastMap_id]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The action of `φ ^ (r + s)` on `GL_ι(W(A)[1/p])` is that of `φ ^ s` followed by that of
`φ ^ r`. -/
theorem wittFrobeniusGL_add (r s : ℕ) :
    wittFrobeniusGL p ι (r + s) A = (wittFrobeniusGL p ι r A).comp (wittFrobeniusGL p ι s A) := by
  ext g i j
  simp [pow_add, RingHom.mul_def, Localization.awayNatCastMap_comp]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The `j`-th iterate of the action of `σ = φ ^ r` on `GL_ι(W(A)[1/p])` is the action of
`σ ^ j = φ ^ (r * j)`. -/
theorem iterate_wittFrobeniusGL (r j : ℕ) :
    (⇑(wittFrobeniusGL p ι r A))^[j] = wittFrobeniusGL p ι (r * j) A := by
  induction j with
  | zero => ext1 g; simp
  | succ j ih =>
    ext1 g
    rw [Function.iterate_succ_apply', ih, mul_add_one, add_comm, wittFrobeniusGL_add,
      MonoidHom.comp_apply]

/-- The Frobenius twist for `σ = φ ^ 0` is the translation by `b`. -/
@[simp]
theorem wittFrobeniusTwist_zero (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) : wittFrobeniusTwist 0 b Λ = b • Λ := by
  rw [wittFrobeniusTwist_def, pow_zero, RingHom.one_def, awayNatCastBaseChange_id]

/-- **Composition of Frobenius twists.** For `σ = φ ^ r` and `τ = φ ^ s`, one has
`b σ(c τ(Λ)) = b σ(c) (σ τ)(Λ)`. -/
theorem wittFrobeniusTwist_wittFrobeniusTwist (r s : ℕ)
    (b c : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b (wittFrobeniusTwist s c Λ) =
      wittFrobeniusTwist (r + s) (b * wittFrobeniusGL p ι r A c) Λ := by
  rw [wittFrobeniusTwist_def s, wittFrobeniusTwist_smul, ← awayNatCastBaseChange_comp,
    wittFrobeniusTwist_def, pow_add, RingHom.mul_def]

/-- Over a perfect ring with `p = 0`, the Frobenius twist `Λ ↦ bσ(Λ)` is a bijection on
lattices. -/
theorem wittFrobeniusTwist_bijective [PerfectRing A p] (hA : (p : A) = 0) (r : ℕ)
    (b : GL ι (Localization.Away (p : 𝕎 A))) :
    Function.Bijective (wittFrobeniusTwist r b) := by
  have hφ : Function.Bijective (WittVector.frobenius : 𝕎 A →+* 𝕎 A) := by
    obtain _ | _ := subsingleton_or_charP_of_natCast_eq_zero (Fact.out : p.Prime) hA
    · exact Function.bijective_of_subsingleton _
    · exact WittVector.frobenius_bijective p A
  have hφr : Function.Bijective ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r : 𝕎 A →+* 𝕎 A) := by
    rw [RingHom.coe_pow]
    exact hφ.iterate r
  simpa only [Function.comp_def, ← wittFrobeniusTwist_def] using
    (MulAction.bijective (β := ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) b).comp (awayNatCastBaseChange_bijective _ hφr)

end FrobeniusTwist

/-- The Frobenius twist `Λ ↦ bσ(Λ)` neither creates nor destroys a bound on the relative position of
two lattices. -/
@[simp]
theorem hasWittRelativePositionLE_wittFrobeniusTwist_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A]
    [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] {μ : ι → ℤ} (r : ℕ)
    (b : GL ι (Localization.Away (p : 𝕎 A)))
    {Λ Λ' : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
      (ι → Localization.Away (p : WittVector p A))} :
    HasWittRelativePositionLE μ (wittFrobeniusTwist r b Λ) (wittFrobeniusTwist r b Λ') ↔
      HasWittRelativePositionLE μ Λ Λ' := by
  rw [wittFrobeniusTwist_def, wittFrobeniusTwist_def, hasWittRelativePositionLE_smul_iff,
    hasWittRelativePositionLE_awayNatCastBaseChange_frobenius_pow_iff]

/-- The Frobenius twist `Λ ↦ bσ(Λ)` does not change the relative position of two lattices. -/
@[simp]
theorem hasWittRelativePosition_wittFrobeniusTwist_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A]
    [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] {μ : ι → ℤ} (r : ℕ)
    (b : GL ι (Localization.Away (p : 𝕎 A)))
    {Λ Λ' : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
      (ι → Localization.Away (p : WittVector p A))} :
    HasWittRelativePosition μ (wittFrobeniusTwist r b Λ) (wittFrobeniusTwist r b Λ') ↔
      HasWittRelativePosition μ Λ Λ' := by
  rw [wittFrobeniusTwist_def, wittFrobeniusTwist_def, hasWittRelativePosition_smul_iff,
    hasWittRelativePosition_awayNatCastBaseChange_frobenius_pow_iff]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type u} [CommRing k]

/-- The base change `GL_ι(W(k)[1/p]) → GL_ι(W(S)[1/p])` along the structure map `k → S`. -/
noncomputable def wittMapGL (S : Type*) [CommRing S] [Algebra k S] :
    GL ι (Localization.Away (p : 𝕎 k)) →* GL ι (Localization.Away (p : 𝕎 S)) :=
  GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map (algebraMap k S)))

/-- The entries of the base change of `g` are the images of the entries of `g`. -/
@[simp]
theorem wittMapGL_apply (S : Type*) [CommRing S] [Algebra k S]
    (g : GL ι (Localization.Away (p : 𝕎 k))) (i j : ι) :
    wittMapGL S g i j =
      Localization.awayNatCastMap p (WittVector.map (algebraMap k S)) (g i j) :=
  GeneralLinearGroup.map_apply _ _ _ _

/-- Base change along `k → S` commutes with the determinant. -/
theorem det_wittMapGL (S : Type*) [CommRing S] [Algebra k S]
    (g : GL ι (Localization.Away (p : 𝕎 k))) :
    GeneralLinearGroup.det (wittMapGL S g) =
      Units.map (Localization.awayNatCastMap p (WittVector.map (p := p) (algebraMap k S)) : _ →* _)
        (GeneralLinearGroup.det g) :=
  GeneralLinearGroup.map_det _ _

/-- Base change along the identity of `k` does nothing. -/
@[simp]
theorem wittMapGL_self (g : GL ι (Localization.Away (p : 𝕎 k))) : wittMapGL k g = g := by
  ext i j
  simp [WittVector.map_id, Localization.awayNatCastMap_id]

/-- Base change along `k → S` followed by a `k`-algebra map `S → T` is base change along `k → T`. -/
@[simp]
theorem map_wittMapGL {S T : Type*} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (f : S →ₐ[k] T) (b : GL ι (Localization.Away (p : 𝕎 k))) :
    GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map (f : S →+* T)))
      (wittMapGL S b) = wittMapGL T b := by
  rw [wittMapGL, wittMapGL, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    ← Localization.awayNatCastMap_comp, ← WittVector.map_comp, f.comp_algebraMap]

/-- Base change along `k → S` commutes with the Frobenius `σ`. -/
@[simp]
theorem wittMapGL_wittFrobeniusGL (S : Type*) [CommRing S] [Algebra k S] (r : ℕ)
    (h : GL ι (Localization.Away (p : 𝕎 k))) :
    wittMapGL S (wittFrobeniusGL p ι r k h) = wittFrobeniusGL p ι r S (wittMapGL S h) := by
  simp only [wittMapGL, wittFrobeniusGL, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, ← Localization.awayNatCastMap_comp,
    WittVector.map_comp_frobenius_pow]

variable {n r : ℕ} {b : GL (Fin n) (Localization.Away (p : WittVector p k))} {μ : Fin n → ℤ}
  {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

/-- The Frobenius twist `Λ ↦ bσ(Λ)` commutes with maps of perfect `k`-algebras. -/
theorem map_wittFrobeniusTwist (f : S ⟶ T)
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    (perfectAlgebraWittLatticeFunctor p n k).map f (wittFrobeniusTwist r (wittMapGL S.obj b) Λ) =
      wittFrobeniusTwist r (wittMapGL T.obj b)
        ((perfectAlgebraWittLatticeFunctor p n k).map f Λ) := by
  rw [perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
    awayNatCastBaseChange_wittFrobeniusTwist, map_wittMapGL]

variable (r b) in
/-- The endomorphism `Λ ↦ bσ(Λ)` of the Witt vector affine Grassmannian over perfect
`k`-algebras of characteristic `p`. -/
noncomputable def wittFrobeniusTwistHom :
    perfectAlgebraWittLatticeFunctor.{u, w} p n k ⟶ perfectAlgebraWittLatticeFunctor p n k where
  app S := ↾fun Λ ↦ wittFrobeniusTwist r (wittMapGL S.obj b) Λ
  naturality S T f := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp only [ConcreteCategory.comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    exact (map_wittFrobeniusTwist f Λ).symm

/-- The component of `TauCeti.ADLV.wittFrobeniusTwistHom` at `S` sends `Λ` to `bσ(Λ)`. -/
@[simp]
theorem wittFrobeniusTwistHom_app : (wittFrobeniusTwistHom r b).app S =
    ↾fun Λ ↦ wittFrobeniusTwist r (wittMapGL S.obj b) Λ :=
  (rfl)

/-- The Frobenius twist `Λ ↦ bσ(Λ)` is an automorphism of the Witt vector affine Grassmannian on
perfect `k`-algebras of characteristic `p`. -/
instance : IsIso (wittFrobeniusTwistHom.{w, u} r b) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun S ↦ (isIso_iff_bijective _).mpr ?_
  have := S.property.perfectRing
  rw [wittFrobeniusTwistHom_app]
  exact wittFrobeniusTwist_bijective S.property.natCast_eq_zero r (wittMapGL S.obj b)

/-- The component of `TauCeti.ADLV.wittFrobeniusTwistHom` at `S`, applied to a lattice. -/
theorem wittFrobeniusTwistHom_app_apply (Λ : (perfectAlgebraWittLatticeFunctor p n k).obj S) :
    (wittFrobeniusTwistHom r b).app S Λ = wittFrobeniusTwist r (wittMapGL S.obj b) Λ :=
  (rfl)

/-- The translation `Λ ↦ h Λ` of the Witt vector affine Grassmannian over perfect `k`-algebras by an
element `h` of `GL_n(W(k)[1/p])`. -/
noncomputable def wittTranslateHom (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    perfectAlgebraWittLatticeFunctor.{u, w} p n k ⟶ perfectAlgebraWittLatticeFunctor p n k where
  app S := ↾fun Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj)) ↦
    wittMapGL S.obj h • Λ
  naturality S T f := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp only [ConcreteCategory.comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
      awayNatCastBaseChange_GL_smul, map_wittMapGL]

/-- The translation by `h` sends `Λ` to `h Λ`. -/
@[simp]
theorem wittTranslateHom_app (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (wittTranslateHom h).app S =
      ↾fun Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
        (Fin n → Localization.Away (p : 𝕎 S.obj)) ↦
        wittMapGL S.obj h • Λ :=
  (rfl)

/-- The component of `TauCeti.ADLV.wittTranslateHom` at `S`, applied to a lattice. -/
theorem wittTranslateHom_app_apply (h : GL (Fin n) (Localization.Away (p : 𝕎 k)))
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    (wittTranslateHom h).app S Λ = wittMapGL S.obj h • Λ :=
  (rfl)

/-- The translation by `1` is the identity. -/
@[simp]
theorem wittTranslateHom_one :
    wittTranslateHom.{w} (1 : GL (Fin n) (Localization.Away (p : 𝕎 k))) = 𝟙 _ := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_)
  rw [wittTranslateHom_app_apply, map_one, one_smul, NatTrans.id_app, ConcreteCategory.id_apply]

/-- The translation by `h` followed by the translation by `g` is the translation by `g h`. -/
@[reassoc (attr := simp)]
theorem wittTranslateHom_comp (g h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittTranslateHom.{w} h ≫ wittTranslateHom g = wittTranslateHom (g * h) := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, wittTranslateHom_app_apply,
    wittTranslateHom_app_apply, wittTranslateHom_app_apply, map_mul, mul_smul]

/-- Translations are automorphisms of the affine Grassmannian. -/
instance (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) : IsIso (wittTranslateHom.{w} h) :=
  ⟨wittTranslateHom h⁻¹, by simp, by simp⟩

/-- The inverse of the translation by `h` is the translation by `h⁻¹`. -/
@[simp]
theorem inv_wittTranslateHom (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    inv (wittTranslateHom.{w} h) = wittTranslateHom h⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

/-- The translations by `h'` and `h` intertwine the Frobenius twists by `b` and by
`h b σ(h')⁻¹`. -/
@[reassoc]
theorem wittTranslateHom_comp_wittFrobeniusTwistHom
    (h h' b : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittTranslateHom.{w} h' ≫
        wittFrobeniusTwistHom r (h * b * (wittFrobeniusGL p (Fin n) r k h')⁻¹) =
      wittFrobeniusTwistHom r b ≫ wittTranslateHom h := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_)
  simp [wittFrobeniusTwist_twistedConj_smul]

variable (r b μ) in
/-- The bounded spherical locus `X_{≤μ}(b)`: the lattices `Λ` such that the relative position of
`Λ` and `bσ(Λ)` at every perfect field point is majorized by `μ`. -/
noncomputable def wittBoundedSphericalLocus :
    Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  obj S := {Λ | HasWittRelativePositionLE μ Λ (wittFrobeniusTwist r (wittMapGL S.obj b) Λ)}
  map {S T} f Λ hΛ := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, ← map_wittFrobeniusTwist,
      perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
    exact HasWittRelativePositionLE.awayNatCastBaseChange hΛ _

variable (r b μ) in
/-- The exact spherical locus `X_μ(b)`: the lattices `Λ` such that the relative position of `Λ` and
`bσ(Λ)` at every perfect field point is `μ` up to reordering. -/
noncomputable def wittSphericalLocus :
    Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  obj S := {Λ | HasWittRelativePosition μ Λ (wittFrobeniusTwist r (wittMapGL S.obj b) Λ)}
  map {S T} f Λ hΛ := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, ← map_wittFrobeniusTwist,
      perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
    exact HasWittRelativePosition.awayNatCastBaseChange hΛ _

variable {Λ : ProjectiveLattice (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj))
  (Fin n → Localization.Away (p : WittVector p S.obj))}

/-- A lattice lies in `X_{≤μ}(b)` when `Λ` and `bσ(Λ)` are in relative position at most `μ` at every
perfect field point. -/
@[simp]
theorem mem_wittBoundedSphericalLocus : Λ ∈ (wittBoundedSphericalLocus r b μ).obj S ↔
    HasWittRelativePositionLE μ Λ (wittFrobeniusTwist r (wittMapGL S.obj b) Λ) :=
  Iff.rfl

/-- A lattice lies in `X_μ(b)` when `Λ` and `bσ(Λ)` are in relative position `μ` at every perfect
field point. -/
@[simp]
theorem mem_wittSphericalLocus : Λ ∈ (wittSphericalLocus r b μ).obj S ↔
    HasWittRelativePosition μ Λ (wittFrobeniusTwist r (wittMapGL S.obj b) Λ) :=
  Iff.rfl

/-- The exact spherical locus `X_μ(b)` is contained in the bounded locus `X_{≤μ}(b)`. -/
theorem wittSphericalLocus_le_wittBoundedSphericalLocus :
    wittSphericalLocus.{w, u} r b μ ≤ wittBoundedSphericalLocus r b μ :=
  fun _ _ hΛ ↦ mem_wittBoundedSphericalLocus.mpr
    (mem_wittSphericalLocus.mp hΛ).hasWittRelativePositionLE

/-- `X_{≤μ}(b) ⊆ X_{≤μ'}(b)` when `μ` is majorized by `μ'`. -/
theorem wittBoundedSphericalLocus_mono {μ' : Fin n → ℤ} (h : Majorizes μ μ') :
    wittBoundedSphericalLocus.{w, u} r b μ ≤ wittBoundedSphericalLocus r b μ' :=
  fun _ _ hΛ ↦ mem_wittBoundedSphericalLocus.mpr ((mem_wittBoundedSphericalLocus.mp hΛ).mono h)

/-- The bounded spherical locus only depends on `μ` up to permutation. -/
@[simp]
theorem wittBoundedSphericalLocus_comp_perm (σ : Equiv.Perm (Fin n)) :
    wittBoundedSphericalLocus.{w, u} r b (μ ∘ σ) = wittBoundedSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittBoundedSphericalLocus, mem_wittBoundedSphericalLocus,
    hasWittRelativePositionLE_comp_perm_iff]

/-- The exact spherical locus only depends on `μ` up to permutation. -/
@[simp]
theorem wittSphericalLocus_comp_perm (σ : Equiv.Perm (Fin n)) :
    wittSphericalLocus.{w, u} r b (μ ∘ σ) = wittSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittSphericalLocus, mem_wittSphericalLocus, hasWittRelativePosition_comp_perm_iff]

/-- Over a nonzero ring, a lattice lies in `X_μ(b)` and in `X_ν(b)` only if `μ` is a permutation of
`ν`: the exact spherical loci for different dominant cocharacters are disjoint. -/
theorem exists_perm_of_mem_wittSphericalLocus [Nontrivial S.obj] {ν : Fin n → ℤ}
    (hμ : Λ ∈ (wittSphericalLocus r b μ).obj S) (hν : Λ ∈ (wittSphericalLocus r b ν).obj S) :
    ∃ σ : Equiv.Perm (Fin n), μ = ν ∘ σ :=
  (mem_wittSphericalLocus.mp hμ).exists_perm (mem_wittSphericalLocus.mp hν)
    (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property).2

/-- Over the zero ring the exact spherical locus contains every lattice. -/
theorem wittSphericalLocus_obj_eq_univ_of_subsingleton [Subsingleton S.obj] :
    (wittSphericalLocus r b μ).obj S = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    mem_wittSphericalLocus.mpr (hasWittRelativePosition_of_subsingleton _ _ _)

/-- Over the zero ring the bounded spherical locus contains every lattice. -/
theorem wittBoundedSphericalLocus_obj_eq_univ_of_subsingleton [Subsingleton S.obj] :
    (wittBoundedSphericalLocus r b μ).obj S = Set.univ :=
  Set.eq_univ_of_univ_subset (wittSphericalLocus_obj_eq_univ_of_subsingleton.ge.trans
    (wittSphericalLocus_le_wittBoundedSphericalLocus S))

/-- For `GL_1 = G_m` (and `GL_0`) the bounded and exact spherical loci agree. -/
theorem wittBoundedSphericalLocus_eq_wittSphericalLocus_of_subsingleton [Subsingleton (Fin n)] :
    wittBoundedSphericalLocus.{w, u} r b μ = wittSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittBoundedSphericalLocus, mem_wittSphericalLocus,
    hasWittRelativePositionLE_iff_of_subsingleton]

/-- The exact locus for `μ = 0` consists of the lattices fixed by `bσ`. -/
theorem mem_wittSphericalLocus_zero_iff :
    Λ ∈ (wittSphericalLocus r b 0).obj S ↔ wittFrobeniusTwist r (wittMapGL S.obj b) Λ = Λ := by
  obtain ⟨_, hS⟩ := CommAlgCat.isPerfectFpAlgebra_iff.mp S.property
  rw [mem_wittSphericalLocus, hasWittRelativePosition_zero_iff hS, eq_comm]

/-- For `b = p^ν` diagonal, `bσ` sends the standard lattice to the diagonal lattice `p^ν Λ₀`. -/
theorem wittFrobeniusTwist_wittMapGL_diagGL_standard (S : Type*) [CommRing S] [Algebra k S]
    [FaithfulSMul (𝕎 S) (Localization.Away (p : 𝕎 S))] (r : ℕ) (ν : ι → ℤ) :
    wittFrobeniusTwist r (wittMapGL S (GeneralLinearGroup.diagonal fun i ↦
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
        (p : 𝕎 k)).unit ^ ν i)) (standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) =
      diagonal ν (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) := by
  rw [wittFrobeniusTwist, awayNatCastBaseChange_standard, wittMapGL, map_diagGL,
    ← diagGL_smul_standard]
  simp only [map_zpow, Localization.unitsMap_awayNatCastMap_unit _ _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S))]

/-- For `b = p^ν` and `S` nonzero, the standard lattice lies in `X_{≤μ}(b)` exactly when `ν` is
majorized by `μ`. -/
theorem standard_mem_wittBoundedSphericalLocus_diagGL_iff [Nontrivial S.obj] {ν : Fin n → ℤ} :
    standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) ∈
        (wittBoundedSphericalLocus r (GeneralLinearGroup.diagonal fun i ↦
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
            (p : 𝕎 k)).unit ^ ν i) μ).obj S ↔ Majorizes ν μ := by
  rw [mem_wittBoundedSphericalLocus, wittFrobeniusTwist_wittMapGL_diagGL_standard,
    hasWittRelativePositionLE_standard_diagonal_iff
      (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property).2]

/-- For `b = p^ν` and `S` nonzero, the standard lattice lies in `X_μ(b)` exactly when `ν` is a
permutation of `μ`. -/
theorem standard_mem_wittSphericalLocus_diagGL_iff [Nontrivial S.obj] {ν : Fin n → ℤ} :
    standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) ∈
        (wittSphericalLocus r (GeneralLinearGroup.diagonal fun i ↦
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
            (p : 𝕎 k)).unit ^ ν i) μ).obj S ↔ ∃ σ : Equiv.Perm (Fin n), ν = μ ∘ σ := by
  rw [mem_wittSphericalLocus, wittFrobeniusTwist_wittMapGL_diagGL_standard,
    hasWittRelativePosition_standard_diagonal_iff
      (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property).2]

/-- The bounded spherical locus is closed in the affine Grassmannian: for each point `Λ` over `S`
there is an ideal `I` of `S` such that the base change of `Λ` along `f : S → T` lies in
`X_{≤μ}(b)` if and only if `f` kills `I`. -/
theorem exists_ideal_map_mem_wittBoundedSphericalLocus_iff (r : ℕ)
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin n → ℤ)
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
        (wittBoundedSphericalLocus r b μ).obj T ↔
          I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨I, hI⟩ := exists_ideal_hasWittRelativePositionLE_iff μ Λ
    (wittFrobeniusTwist r (wittMapGL S.obj b) Λ)
  refine ⟨I, fun {T} f ↦ ?_⟩
  rw [mem_wittBoundedSphericalLocus, ← map_wittFrobeniusTwist,
    perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
  exact hI (CommAlgCat.isPerfectFpAlgebra_iff.mp T.property).2 (f.hom.hom : S.obj →+* T.obj)

/-- The exact spherical locus is open in the bounded one: for each point `Λ` over `S` there is an
ideal `J` of `S` such that the base change of `Λ` along `f : S → T` lies in `X_μ(b)` if and only
if it lies in `X_{≤μ}(b)` and `J` generates the unit ideal of `T`. -/
theorem exists_ideal_map_mem_wittSphericalLocus_iff (r : ℕ)
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin n → ℤ)
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    ∃ J : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
        (wittSphericalLocus r b μ).obj T ↔ (perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
          (wittBoundedSphericalLocus r b μ).obj T ∧
            J.map (f.hom.hom : S.obj →+* T.obj) = ⊤ := by
  obtain ⟨J, hJ⟩ := exists_ideal_hasWittRelativePosition_iff μ Λ
    (wittFrobeniusTwist r (wittMapGL S.obj b) Λ)
  refine ⟨J, fun {T} f ↦ ?_⟩
  rw [mem_wittBoundedSphericalLocus, mem_wittSphericalLocus, ← map_wittFrobeniusTwist,
    perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
  exact hJ (CommAlgCat.isPerfectFpAlgebra_iff.mp T.property).2 (f.hom.hom : S.obj →+* T.obj)

/-- Changing `b` to its `σ`-conjugate `h b σ(h)⁻¹` translates `X_{≤μ}(b)` by `h`. -/
theorem smul_mem_wittBoundedSphericalLocus_twistedConj_iff
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittMapGL S.obj h • Λ ∈
        (wittBoundedSphericalLocus r (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ).obj S ↔
      Λ ∈ (wittBoundedSphericalLocus r b μ).obj S := by
  rw [mem_wittBoundedSphericalLocus, mem_wittBoundedSphericalLocus, map_mul, map_mul, map_inv,
    wittMapGL_wittFrobeniusGL, wittFrobeniusTwist_twistedConj_smul,
    hasWittRelativePositionLE_smul_iff]

/-- Changing `b` to its `σ`-conjugate `h b σ(h)⁻¹` translates `X_μ(b)` by `h`. -/
theorem smul_mem_wittSphericalLocus_twistedConj_iff
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittMapGL S.obj h • Λ ∈
        (wittSphericalLocus r (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ).obj S ↔
      Λ ∈ (wittSphericalLocus r b μ).obj S := by
  rw [mem_wittSphericalLocus, mem_wittSphericalLocus, map_mul, map_mul, map_inv,
    wittMapGL_wittFrobeniusGL, wittFrobeniusTwist_twistedConj_smul,
    hasWittRelativePosition_smul_iff]

section Field

variable {K : Type w} [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}

/-- On a perfect field point, membership in `X_{≤μ}(b)` is the relative position bound for
`Λ` and `bσ(Λ)` over the discrete valuation ring `W(K)`. -/
theorem mem_wittBoundedSphericalLocus_field_iff
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (wittBoundedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ Λ
        (wittFrobeniusTwist r (wittMapGL K b) Λ) :=
  mem_wittBoundedSphericalLocus.trans hasWittRelativePositionLE_iff_hasRelativePositionLE

/-- On a perfect field point, membership in `X_μ(b)` is the relative position `μ` of `Λ` and
`bσ(Λ)` over the discrete valuation ring `W(K)`. -/
theorem mem_wittSphericalLocus_field_iff
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (wittSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ Λ
        (wittFrobeniusTwist r (wittMapGL K b) Λ) :=
  mem_wittSphericalLocus.trans hasWittRelativePosition_iff_hasRelativePosition

/-- On a perfect field point, `X_{≤μ}(b)` is the union of the exact loci `X_ν(b)` over the `ν`
majorized by `μ`. By `TauCeti.ADLV.smul_standard_mem_wittSphericalLocus_iff` these are the lattices
`g Λ₀` with `g⁻¹ b σ(g)` in the union of the double cosets `GL_n(W(K)) p^ν GL_n(W(K))`. -/
theorem wittBoundedSphericalLocus_obj_field_eq_biUnion :
    (wittBoundedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ =
      ⋃ (ν : Fin n → ℤ) (_ : Majorizes ν μ),
        (wittSphericalLocus r b ν).obj ⟨CommAlgCat.of k K, hK⟩ := by
  refine Set.ext fun (Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
    (Fin n → Localization.Away (p : 𝕎 K))) ↦ ?_
  rw [mem_wittBoundedSphericalLocus_field_iff, hasRelativePositionLE_iff]
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun ν ↦ and_comm.trans
    (and_congr_right fun _ ↦ mem_wittSphericalLocus_field_iff.symm)

/-- On a perfect field point, the lattice `g Λ₀` lies in `X_μ(b)` if and only if the coset
`g GL_n(W(K))` is an affine Deligne–Lusztig point for `b` and `p^μ`, that is
`g⁻¹ b σ(g) ∈ GL_n(W(K)) p^μ GL_n(W(K))`. -/
theorem smul_standard_mem_wittSphericalLocus_iff
    (g : GL (Fin n) (Localization.Away (p : 𝕎 K))) :
    (g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n) :
        (perfectAlgebraWittLatticeFunctor p n k).obj ⟨CommAlgCat.of k K, hK⟩) ∈
        (wittSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      (g : GL (Fin n) (Localization.Away (p : 𝕎 K)) ⧸
          (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))).range) ∈
        affineDeligneLusztigPoints (wittFrobeniusGL p (Fin n) r K)
          (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))).range
          (wittMapGL K b) (GeneralLinearGroup.diagonal fun i ↦
            (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K))
              (p : 𝕎 K)).unit ^ μ i) := by
  rw [mk_mem_affineDeligneLusztigPoints_iff _ mapsTo_wittFrobeniusGL_range,
    MonoidHom.twistedConjugate_apply, mem_wittSphericalLocus_field_iff,
    wittFrobeniusTwist_smul_standard, hasRelativePosition_smul_standard_iff, mul_assoc]

/-- A perfect field point of `X_{≤μ}(b)` forces `det b` to be a unit of `W(K)` times
`p ^ (∑ i, μ i)`. -/
theorem exists_det_wittMapGL_eq_of_mem_wittBoundedSphericalLocus
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))}
    (hΛ : Λ ∈ (wittBoundedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩) :
    ∃ u : (𝕎 K)ˣ, GeneralLinearGroup.det (wittMapGL K b) =
      Units.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K))) u *
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K))
          (p : 𝕎 K)).unit ^ ∑ i, μ i := by
  obtain ⟨a, ha, haμ⟩ :=
    hasRelativePositionLE_iff.mp (mem_wittBoundedSphericalLocus_field_iff.mp hΛ)
  obtain ⟨c, hc⟩ := exists_hasRelativePosition
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
    (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)) Λ (WittVector.irreducible p)
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) Λ
  -- `det g = v pᶜ` and `det (b σ(g)) = u pᵃ det g`, with `σ(det g) = σ(v) pᶜ`.
  have hc : HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) c
      ((1 : GL (Fin n) (Localization.Away (p : 𝕎 K))) •
        standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n))
      (g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)) := by
    rwa [one_smul]
  obtain ⟨v, hv⟩ := hc.exists_det_eq
  rw [wittFrobeniusTwist_smul_standard] at ha
  obtain ⟨u, hu⟩ := ha.exists_det_eq
  rw [map_one, mul_one] at hv
  refine ⟨u * v * (Units.map
    (((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r : 𝕎 K →+* 𝕎 K) : 𝕎 K →* 𝕎 K) v)⁻¹, ?_⟩
  simp only [map_mul, det_wittFrobeniusGL, hv, map_zpow,
    Localization.unitsMap_awayNatCastMap_algebraMap,
    Localization.unitsMap_awayNatCastMap_unit _ _ _
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))] at hu
  -- What remains is a cancellation, stated in an abstract commutative group to keep `simp` fast.
  have key {G : Type w} [CommGroup G] {d x y z P Q : G} (h : d * (z * Q) = x * P * (y * Q)) :
      d = x * y * z⁻¹ * P := by
    rw [eq_mul_inv_of_mul_eq h]
    simp [mul_comm, mul_left_comm, mul_assoc]
  rw [map_mul, map_mul, map_inv, ← haμ.sum]
  exact key hu

end Field

end TauCeti.ADLV
