/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Tactic.LinearCombination
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Basic

/-!
# Conjugations of signed hermitian spaces and the anti-involution of the unitary group

Let `(V, k)` be a signed hermitian space over a commutative ring `K` with involution `σ`. A
**conjugation** of `(V, k)` is a `σ`-semilinear involution `c` of `V` with
`k (c x) (c y) = σ (k x y)`. For instance, if `b` is a basis whose Gram matrix has entries fixed
by `σ`, such as an orthogonal basis of a hermitian space, the coefficient conjugation
`∑ aᵢ bᵢ ↦ ∑ σ (aᵢ) bᵢ` is a conjugation (`TauCeti.SignedHermitianSpace.Conjugation.ofBasis`).
Conjugating by `c` is an automorphism `g ↦ c g c` of the unitary group `U(V)`, and composing it
with inversion gives the anti-involution `ι (g) = c g⁻¹ c` of `U(V)`. This is the anti-involution
in the theorem of Aizenbud, Gourevitch, Rallis and Schiffmann (not proved here): for unitary
groups `U(W) ⊂ U(V)` of codimension one over a non-archimedean local field of characteristic
zero, and a conjugation `c` of `V` extending one of `W`, distributions on `U(V)` invariant under
conjugation by `U(W)` are invariant under `ι`, which yields multiplicity one through the
Gelfand–Kazhdan criterion.

Every finite-dimensional hermitian space over a field has a conjugation
(`TauCeti.SignedHermitianSpace.Conjugation.nonempty`), and so does every finite free hermitian
space over the split algebra `F × F` with the exchange involution
(`TauCeti.SignedHermitianSpace.Conjugation.nonempty_split`). A skew-hermitian space need not have
one: on the complex line with `k x y = conj x * i * y`, a conjugation `c x = λ conj x` would need
`|λ|² = -1`. On a free signed hermitian space of rank one `ι` is the identity
(`TauCeti.SignedHermitianSpace.Conjugation.unop_antiInvolution_eq_self_of_finrank_eq_one`).

## Main definitions

* `TauCeti.SignedHermitianSpace.Conjugation`: conjugations of a signed hermitian space.
* `TauCeti.SignedHermitianSpace.Conjugation.ofBasis`: the conjugation fixing a basis whose Gram
  matrix has `σ`-fixed entries.
* `TauCeti.SignedHermitianSpace.Conjugation.prod`,
  `TauCeti.SignedHermitianSpace.Conjugation.map`: conjugations of orthogonal sums, and transport
  along isometric equivalences.
* `TauCeti.SignedHermitianSpace.Conjugation.conjIsometry`: the automorphism `g ↦ c g c` of `U(V)`.
* `TauCeti.SignedHermitianSpace.Conjugation.antiInvolution`: the anti-automorphism
  `g ↦ c g⁻¹ c` of `U(V)`.

## Main statements

* `TauCeti.SignedHermitianSpace.Conjugation.unop_antiInvolution_unop_antiInvolution`,
  `TauCeti.SignedHermitianSpace.Conjugation.unop_antiInvolution_mul`: `ι (ι g) = g` and
  `ι (g g') = ι g' ι g`.
* `TauCeti.SignedHermitianSpace.Conjugation.unop_antiInvolution_normOneSubgroupToIsometryGroup`:
  `ι` fixes the scalar isometries, so it is the identity on a unitary line.
* `TauCeti.SignedHermitianSpace.Conjugation.conjIsometry_map`,
  `TauCeti.SignedHermitianSpace.Conjugation.unop_antiInvolution_map`: transporting a conjugation
  along an isometric equivalence transports its conjugation of isometries and its anti-involution.
* `TauCeti.SignedHermitianSpace.Conjugation.eq_ofBasis`: a conjugation is determined by a basis
  that it fixes.
* `TauCeti.SignedHermitianSpace.Conjugation.nonempty`,
  `TauCeti.SignedHermitianSpace.Conjugation.nonempty_split`: existence of conjugations.

## References

* A. Aizenbud, D. Gourevitch, S. Rallis and G. Schiffmann, *Multiplicity one theorems*, Ann. of
  Math. 172 (2010), 1407–1434, Theorem 2′.
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §14.
-/

public section

open Module

namespace TauCeti

namespace SignedHermitianSpace

variable {K V V₁ V₂ : Type*} [CommRing K] {σ : K →+* K} {ε : ℤˣ}
  [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- A **conjugation** of a signed hermitian space `(V, k)` over a ring with involution `σ`: a
`σ`-semilinear involution `c` of `V` with `k (c x) (c y) = σ (k x y)`. In a basis fixed by `c`
it is the coefficient conjugation `∑ aᵢ bᵢ ↦ ∑ σ (aᵢ) bᵢ`. -/
structure Conjugation (H : SignedHermitianSpace K V σ ε) where
  /-- The underlying `σ`-semilinear map. -/
  toSemilinearMap : V →ₛₗ[σ] V
  /-- A conjugation is an involution. -/
  involutive' : Function.Involutive toSemilinearMap
  /-- A conjugation conjugates the values of the form. -/
  map_app' : ∀ x y, H.form (toSemilinearMap x) (toSemilinearMap y) = σ (H.form x y)

namespace Conjugation

variable {H : SignedHermitianSpace K V σ ε} {H₁ : SignedHermitianSpace K V₁ σ ε}
  {H₂ : SignedHermitianSpace K V₂ σ ε}

instance : FunLike (Conjugation H) V V where
  coe c := c.toSemilinearMap
  coe_injective c d h := by
    cases c
    cases d
    congr
    exact DFunLike.coe_injective h

instance : SemilinearMapClass (Conjugation H) σ V V where
  map_add c := c.toSemilinearMap.map_add
  map_smulₛₗ c := c.toSemilinearMap.map_smulₛₗ

@[ext]
theorem ext {c d : Conjugation H} (h : ∀ x, c x = d x) : c = d :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toSemilinearMap (c : Conjugation H) : ⇑c.toSemilinearMap = c :=
  (rfl)

variable (c : Conjugation H)

/-- A conjugation is an involution. -/
theorem involutive : Function.Involutive c :=
  c.involutive'

/-- A conjugation is `σ`-semilinear: `c (a • x) = σ a • c x`. As for `LinearMap.map_smulₛₗ`,
the class lemma `map_smulₛₗ` is not a `simp` lemma, so this specialization is. -/
@[simp]
protected theorem map_smulₛₗ (a : K) (x : V) : c (a • x) = σ a • c x :=
  map_smulₛₗ c a x

@[simp]
theorem apply_apply (x : V) : c (c x) = x :=
  c.involutive x

/-- A conjugation conjugates the values of the form: `k (c x) (c y) = σ (k x y)`. -/
@[simp]
theorem map_app (x y : V) : H.form (c x) (c y) = σ (H.form x y) :=
  c.map_app' x y

include c in
/-- The involution `σ` acts trivially on scalars of a space with a conjugation:
`σ (σ a) • x = a • x`. -/
theorem map_map_smul (a : K) (x : V) : σ (σ a) • x = a • x := by
  conv_rhs => rw [← c.apply_apply (a • x)]
  rw [map_smulₛₗ, map_smulₛₗ, c.apply_apply]

/-! ### Conjugation of isometries -/

/-- The linear automorphism `c g c` of `V`, for a linear automorphism `g`. -/
private def conjLinearEquiv (g : V ≃ₗ[K] V) : V ≃ₗ[K] V where
  toFun x := c (g (c x))
  invFun x := c (g.symm (c x))
  map_add' x y := by simp
  map_smul' a x := by
    rw [map_smulₛₗ, LinearEquiv.map_smulₛₗ, map_smulₛₗ, RingHom.id_apply, RingHom.id_apply,
      c.map_map_smul]
  left_inv x := by simp
  right_inv x := by simp

private theorem conjLinearEquiv_apply (g : V ≃ₗ[K] V) (x : V) :
    c.conjLinearEquiv g x = c (g (c x)) :=
  (rfl)

private theorem conjLinearEquiv_mem_isometryGroup {g : V ≃ₗ[K] V}
    (hg : g ∈ H.form.isometryGroup) : c.conjLinearEquiv g ∈ H.form.isometryGroup :=
  LinearMap.mem_isometryGroup_iff.2 fun x y ↦ by
    rw [conjLinearEquiv_apply, conjLinearEquiv_apply, c.map_app,
      LinearMap.mem_isometryGroup_iff.1 hg, c.map_app, ← c.map_app, ← c.map_app, c.apply_apply,
      c.apply_apply]

/-- **The conjugate of an isometry.** Conjugating by `c` is the automorphism `g ↦ c g c` of the
unitary group of `(V, k)`. -/
def conjIsometry : H.form.isometryGroup ≃* H.form.isometryGroup where
  toFun g := ⟨c.conjLinearEquiv g, c.conjLinearEquiv_mem_isometryGroup g.property⟩
  invFun g := ⟨c.conjLinearEquiv g, c.conjLinearEquiv_mem_isometryGroup g.property⟩
  left_inv g := by ext; simp [conjLinearEquiv_apply]
  right_inv g := by ext; simp [conjLinearEquiv_apply]
  map_mul' g g' := by ext; simp [conjLinearEquiv_apply, mul_apply_eq_comp]

/-- The conjugate isometry `c g c` sends `x` to `c (g (c x))`. -/
@[simp]
theorem conjIsometry_apply_apply (g : H.form.isometryGroup) (x : V) :
    ((c.conjIsometry g : H.form.isometryGroup) : V ≃ₗ[K] V) x =
      c ((g : V ≃ₗ[K] V) (c x)) :=
  (rfl)

/-- Conjugating twice by `c` is the identity. -/
@[simp]
theorem conjIsometry_conjIsometry (g : H.form.isometryGroup) :
    c.conjIsometry (c.conjIsometry g) = g := by
  ext
  simp

/-- Conjugation by `c` is its own inverse. -/
@[simp]
theorem conjIsometry_symm : c.conjIsometry.symm = c.conjIsometry :=
  (rfl)

/-! ### The anti-involution of the unitary group -/

/-- **The anti-involution of the unitary group** attached to a conjugation `c`: the
anti-automorphism `ι (g) = c g⁻¹ c` of `U(V)`, as an isomorphism with the opposite group. It
reverses products (`TauCeti.SignedHermitianSpace.Conjugation.unop_antiInvolution_mul`) and is
an involution
(`TauCeti.SignedHermitianSpace.Conjugation.unop_antiInvolution_unop_antiInvolution`). -/
def antiInvolution : H.form.isometryGroup ≃* H.form.isometryGroupᵐᵒᵖ :=
  c.conjIsometry.trans (MulEquiv.inv' _)

/-- The anti-involution is `ι (g) = c g⁻¹ c`. -/
@[simp]
theorem unop_antiInvolution (g : H.form.isometryGroup) :
    (c.antiInvolution g).unop = c.conjIsometry g⁻¹ := by
  simp [antiInvolution]

/-- The inverse of the anti-involution is `ι` again: it sends `g` to `c g⁻¹ c`. -/
@[simp]
theorem antiInvolution_symm_apply (g : H.form.isometryGroupᵐᵒᵖ) :
    c.antiInvolution.symm g = c.conjIsometry g.unop⁻¹ := by
  rw [MulEquiv.symm_apply_eq]
  apply MulOpposite.unop_injective
  simp [← map_inv]

/-- The anti-involution sends `g` to `x ↦ c (g⁻¹ (c x))`. -/
theorem unop_antiInvolution_apply_apply (g : H.form.isometryGroup) (x : V) :
    (((c.antiInvolution g).unop : H.form.isometryGroup) : V ≃ₗ[K] V) x =
      c ((g : V ≃ₗ[K] V).symm (c x)) := by
  rw [unop_antiInvolution, conjIsometry_apply_apply, Subgroup.coe_inv, LinearEquiv.coe_inv]

/-- The anti-involution is an involution: `ι (ι g) = g`. -/
theorem unop_antiInvolution_unop_antiInvolution (g : H.form.isometryGroup) :
    (c.antiInvolution (c.antiInvolution g).unop).unop = g := by
  simp [← map_inv]

/-- The anti-involution reverses products: `ι (g g') = ι g' ι g`. -/
theorem unop_antiInvolution_mul (g g' : H.form.isometryGroup) :
    (c.antiInvolution (g * g')).unop = (c.antiInvolution g').unop * (c.antiInvolution g).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- **The anti-involution fixes the scalar isometries.** Multiplication by a unit `z` with
`σ z * z = 1` is fixed by `ι`: `c (z⁻¹ • c x) = σ (z⁻¹) • x = z • x`. Inversion alone would send it
to multiplication by `z⁻¹`. -/
theorem unop_antiInvolution_normOneSubgroupToIsometryGroup (z : normOneSubgroup σ) :
    (c.antiInvolution (H.form.normOneSubgroupToIsometryGroup z)).unop =
      H.form.normOneSubgroupToIsometryGroup z := by
  have hz : σ ((z : Kˣ) : K) = (((z : Kˣ)⁻¹ : Kˣ) : K) :=
    Units.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans (mem_normOneSubgroup.1 z.property))
  have hsymm (y : V) : ((H.form.normOneSubgroupToIsometryGroup z : H.form.isometryGroup) :
      V ≃ₗ[K] V).symm y = (((z : Kˣ)⁻¹ : Kˣ) : K) • y := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.coe_normOneSubgroupToIsometryGroup_apply, smul_smul,
      Units.mul_inv, one_smul]
  ext x
  rw [unop_antiInvolution_apply_apply, LinearMap.coe_normOneSubgroupToIsometryGroup_apply, hsymm,
    c.map_smulₛₗ, c.apply_apply, ← hz, c.map_map_smul]

/-- **The anti-involution of a unitary line is the identity.** On a signed hermitian space that is
free of rank one over a commutative ring, for instance a line over a field or a free
line over `F × F`, every isometry is a scalar `z` with `σ z * z = 1`, and
`ι (z) = σ (z⁻¹) = z`. -/
theorem unop_antiInvolution_eq_self_of_finrank_eq_one [Module.Free K V]
    (hV : finrank K V = 1) (g : H.form.isometryGroup) : (c.antiInvolution g).unop = g := by
  cases subsingleton_or_nontrivial K
  · -- Over the zero ring `V` is zero, so `U(V)` is trivial.
    have : Subsingleton V := Module.subsingleton K V
    exact Subtype.ext <| LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _
  obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hV
    (g : V ≃ₗ[K] V).toLinearMap
  have hg (w : V) : (g : V ≃ₗ[K] V) w = a • w := by simpa using LinearMap.congr_fun ha w
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hV
  have he (w : V) : e.symm w • e 1 = w := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  have hnorm : σ a * a = 1 := by
    have h := LinearMap.mem_isometryGroup_iff.1 g.property (e 1) (e 1)
    simp only [hg, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at h
    have h0 : (σ a * a - 1) • e 1 = 0 := H.separatingRight _ fun x ↦ by
      rw [← he x, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        RingHom.id_apply]
      linear_combination (σ (e.symm x)) * h
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.map_eq_zero_iff] at h0
    exact sub_eq_zero.1 h0
  let z : normOneSubgroup σ :=
    ⟨⟨a, σ a, by rw [mul_comm, hnorm], hnorm⟩, mem_normOneSubgroup.2 hnorm⟩
  have hz : g = H.form.normOneSubgroupToIsometryGroup z := Subtype.ext <| LinearEquiv.ext fun w ↦ by
    rw [LinearMap.coe_normOneSubgroupToIsometryGroup_apply, hg]
  rw [hz, unop_antiInvolution_normOneSubgroupToIsometryGroup]

/-! ### Constructions of conjugations -/

/-- The **orthogonal sum** of two conjugations: `(x₁, x₂) ↦ (c₁ x₁, c₂ x₂)` on `H₁ ⊥ H₂`. -/
def prod (c₁ : Conjugation H₁) (c₂ : Conjugation H₂) : Conjugation (H₁.prod H₂) where
  toSemilinearMap :=
    { toFun x := (c₁ x.1, c₂ x.2)
      map_add' x y := by simp
      map_smul' a x := by simp }
  involutive' x := by simp
  map_app' x y := by simp

@[simp]
theorem prod_apply (c₁ : Conjugation H₁) (c₂ : Conjugation H₂) (x : V₁ × V₂) :
    c₁.prod c₂ x = (c₁ x.1, c₂ x.2) :=
  (rfl)

/-- The **transport** of a conjugation of `H₁` along an isometric equivalence `e : H₁ ≅ H₂`: the
conjugation `e c e⁻¹` of `H₂`. -/
def map (c : Conjugation H₁) (e : IsometryEquiv H₁ H₂) : Conjugation H₂ where
  toSemilinearMap :=
    { toFun x := e (c (e.symm x))
      map_add' x y := by simp
      map_smul' a x := by simp }
  involutive' x := by simp
  map_app' x y := by simp [IsometryEquiv.map_app]

/-- The transported conjugation is `e c e⁻¹`. -/
theorem map_apply (c : Conjugation H₁) (e : IsometryEquiv H₁ H₂) (x : V₂) :
    c.map e x = e (c (e.symm x)) :=
  (rfl)

/-- The transport of `c` along `e` sends `e x` to `e (c x)`. -/
@[simp]
theorem map_apply_apply (c : Conjugation H₁) (e : IsometryEquiv H₁ H₂) (x : V₁) :
    c.map e (e x) = e (c x) := by
  simp [map_apply]

/-- Transport along the identity is the identity. -/
@[simp]
theorem map_refl (c : Conjugation H) : c.map (.refl H) = c := by
  ext x
  rw [map_apply, IsometryEquiv.refl_apply,
    ((IsometryEquiv.refl H).symm_apply_eq (x := x)).2 (IsometryEquiv.refl_apply x).symm]

/-- Transport along a composite is the composite of the transports. -/
theorem map_trans {V₃ : Type*} [AddCommGroup V₃] [Module K V₃]
    {H₃ : SignedHermitianSpace K V₃ σ ε} (c : Conjugation H₁) (e : IsometryEquiv H₁ H₂)
    (e' : IsometryEquiv H₂ H₃) : c.map (e.trans e') = (c.map e).map e' := by
  ext x
  obtain ⟨x, rfl⟩ := EquivLike.surjective (e.trans e') x
  rw [map_apply_apply, IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, map_apply_apply,
    map_apply_apply]

/-- **Transport of the conjugation of isometries.** The conjugate by the transported conjugation
of the transported isometry `e g e⁻¹` is the transport of the conjugate `c g c`. -/
theorem conjIsometry_map (c : Conjugation H₁) (e : IsometryEquiv H₁ H₂)
    (g : H₁.form.isometryGroup) :
    (c.map e).conjIsometry (e.isometryGroupCongr g) = e.isometryGroupCongr (c.conjIsometry g) := by
  ext x
  simp [map_apply]

/-- **Transport of the anti-involution.** The anti-involution of the transported conjugation
sends the transported isometry `e g e⁻¹` to the transport of `c g⁻¹ c`. -/
theorem unop_antiInvolution_map (c : Conjugation H₁) (e : IsometryEquiv H₁ H₂)
    (g : H₁.form.isometryGroup) :
    ((c.map e).antiInvolution (e.isometryGroupCongr g)).unop =
      e.isometryGroupCongr (c.antiInvolution g).unop := by
  rw [unop_antiInvolution, unop_antiInvolution, ← map_inv, conjIsometry_map]

section OfBasis

variable [RingHomInvPair σ σ] {ι : Type*} [Fintype ι] (b : Basis ι K V)
  (hb : ∀ i j, σ (H.form (b i) (b j)) = H.form (b i) (b j))

omit [RingHomInvPair σ σ] in
/-- The coordinate conjugation in `b` is `∑ aᵢ bᵢ ↦ ∑ σ (aᵢ) bᵢ`. -/
private theorem semilinearMap_apply_eq_sum (x : V) :
    b.semilinearMap σ b x = ∑ i, σ (b.repr x i) • b i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smulₛₗ, Basis.semilinearMap_apply_self]

include hb in
/-- The **conjugation fixing a basis** `b` whose Gram matrix `k (bᵢ) (bⱼ)` has entries fixed by
`σ`: the coefficient conjugation `∑ aᵢ bᵢ ↦ ∑ σ (aᵢ) bᵢ`, which is
`Module.Basis.semilinearMap σ b b`. For instance `b` can be an orthogonal basis of a hermitian
space. -/
noncomputable def ofBasis : Conjugation H where
  toSemilinearMap := b.semilinearMap σ b
  involutive' x := b.ext_elem fun i ↦ by simp
  map_app' x y := by
    rw [semilinearMap_apply_eq_sum, semilinearMap_apply_eq_sum]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_mul, RingHomInvPair.comp_apply_eq₂, hb, RingHom.id_apply]

/-- The coordinates of `c x` in `b` are the conjugates of those of `x`. -/
@[simp]
theorem repr_ofBasis_apply (x : V) (i : ι) : b.repr (ofBasis b hb x) i = σ (b.repr x i) :=
  b.repr_semilinearMap_apply σ b x i

/-- The conjugation fixing `b` is `∑ aᵢ bᵢ ↦ ∑ σ (aᵢ) bᵢ`. -/
theorem ofBasis_apply (x : V) : ofBasis b hb x = ∑ i, σ (b.repr x i) • b i := by
  rw [← b.sum_repr (ofBasis b hb x)]
  simp only [repr_ofBasis_apply]

/-- The conjugation fixing `b` fixes each `bᵢ`. -/
@[simp]
theorem ofBasis_apply_basis (i : ι) : ofBasis b hb (b i) = b i :=
  b.semilinearMap_apply_self σ b i

/-- **A conjugation is determined by a basis it fixes.** -/
theorem eq_ofBasis {c : Conjugation H} (hc : ∀ i, c (b i) = b i) : c = ofBasis b hb := by
  ext x
  exact LinearMap.congr_fun
    (b.ext (f₁ := c.toSemilinearMap) (f₂ := (ofBasis b hb).toSemilinearMap) fun i ↦ by simp [hc]) x

end OfBasis

/-! ### Existence of conjugations -/

/-- The zero map is a conjugation of the zero space. -/
private def ofSubsingleton [Subsingleton V] : Conjugation H where
  toSemilinearMap := 0
  involutive' x := Subsingleton.elim _ _
  map_app' x y := by simp [Subsingleton.elim x 0]

/-- For the identity involution, the identity of `V` is a conjugation. -/
private def ofForallEq (hσ : ∀ z, σ z = z) : Conjugation H where
  toSemilinearMap :=
    { toFun x := x
      map_add' x y := rfl
      map_smul' a x := by simp [hσ] }
  involutive' x := rfl
  map_app' x y := (hσ _).symm

/-- **Existence of conjugations over a field.** A finite-dimensional hermitian space over a field
has a conjugation. See `TauCeti.SignedHermitianSpace.Conjugation.ofBasis` for explicit
conjugations. -/
theorem nonempty {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {σ : K →+* K} (H : SignedHermitianSpace K V σ 1) : Nonempty (Conjugation H) := by
  cases subsingleton_or_nontrivial V
  · exact ⟨ofSubsingleton⟩
  -- For the identity involution, take the identity; otherwise, the coefficient conjugation in an
  -- orthogonal basis.
  by_cases hσ : ∃ z, σ z ≠ z
  swap
  · exact ⟨ofForallEq (by simpa using hσ)⟩
  have : RingHomInvPair σ σ := ⟨RingHom.ext H.map_map_eq_of_nontrivial,
    RingHom.ext H.map_map_eq_of_nontrivial⟩
  obtain ⟨b, hb, -⟩ := H.exists_isOrthoᵢ_basis hσ
  refine ⟨ofBasis b fun i j ↦ ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · simpa using H.apply_form_self (b i)
  · simp [hb hij]

/-- **Existence of conjugations over `F × F`.** Let `σ` be the involution `(a, b) ↦ (b, a)` of
`F × F`. A finite free hermitian space over `F × F` has a conjugation. See
`TauCeti.SignedHermitianSpace.Conjugation.ofBasis` for explicit conjugations. -/
theorem nonempty_split {F V : Type*} [Field F] [AddCommGroup V] [Module (F × F) V]
    [Module.Free (F × F) V] [Module.Finite (F × F) V] {σ : F × F →+* F × F}
    (hσ : ∀ x, σ x = x.swap) (H : SignedHermitianSpace (F × F) V σ 1) :
    Nonempty (Conjugation H) := by
  have hσσ (x : F × F) : σ (σ x) = x := by simp [hσ]
  have : RingHomInvPair σ σ := ⟨RingHom.ext hσσ, RingHom.ext hσσ⟩
  -- The coefficient conjugation in an orthonormal basis.
  obtain ⟨T, hT⟩ := H.exists_linearEquiv_form_eq_sum_split hσ rfl
  let b := (Pi.basisFun (F × F) (Fin (finrank (F × F) V))).map T
  refine ⟨ofBasis b fun i j ↦ ?_⟩
  simp only [b, Basis.map_apply, Pi.basisFun_apply, hT]
  simp [Pi.single_apply, apply_ite σ, hσ]

end Conjugation

end SignedHermitianSpace

end TauCeti
