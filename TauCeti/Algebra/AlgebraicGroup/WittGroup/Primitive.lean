/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.WittGroup.Transition
public import TauCeti.Algebra.Bialgebra.Hom.Convolution
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Primitive
public import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism

/-!
# Primitive Witt vectors and homomorphisms to the Witt group

Let `H` be a commutative bialgebra over a commutative ring `R`, that is, the coordinate algebra of
an affine monoid scheme `G` over `R`. If `H` is a Hopf algebra, then `G` is an affine group scheme.
A Witt vector `x ∈ W_n(H)` is *primitive* (`TauCeti.WittGroup.primitive`) if

`Δ(x) = x ⊗ 1 + 1 ⊗ x` in `W_n(H ⊗[R] H)`,

where the sum is that of Witt vectors: the comultiplications of the coordinates of `x` are given by
the Witt addition polynomials. The counits of the coordinates then vanish. The primitive Witt
vectors form a subgroup of `W_n(H)`, and they are the homomorphisms `G → W_n` to the Witt vector
group (`TauCeti.WittGroup.primitiveMulEquiv`), where `x` corresponds to the homomorphism with
coordinates `x₀, …, x_{n-1}`. For `n = 1` they are the primitive elements of `H`, that is, the
homomorphisms `G → 𝔾ₐ`.

The zeroth coordinate of a homomorphism `G → W_{n+1}` is a homomorphism `G → 𝔾ₐ`, and if it
vanishes, the homomorphism factors through the Verschiebung `W_n → W_{n+1}`. So a bialgebra without
nonzero primitive elements has no nonzero primitive Witt vectors of any length. This applies to the
monoid algebras `R[M]` of commutative monoids. When `M` is a group, it says that the diagonalizable
group `D(M)` has no nontrivial homomorphisms to `W_n`; an example is `μ_p`.

When `R` is a perfect ring of characteristic `p`, the groups of primitive Witt vectors are modules
over the Dieudonné ring and their colimit along the Verschiebung is the contravariant Dieudonné
module of a unipotent group; see `TauCeti.UnipotentDieudonneModule`.

## Main declarations

* `TauCeti.WittGroup.primitive p n R H`: the subgroup of primitive Witt vectors in `W_n(H)`,
  characterized on coordinates by `TauCeti.WittGroup.mem_primitive_iff_comul_coeff`.
* `TauCeti.WittGroup.primitiveMulEquiv`: the primitive Witt vectors are the bialgebra homomorphisms
  from the coordinate algebra of `W_n` to `H`, with the convolution product. The identification is
  natural in `H` (`TauCeti.WittGroup.toAdd_primitiveMulEquiv_convPostcomp`) and compatible with the
  truncations (`TauCeti.WittGroup.toAdd_primitiveMulEquiv_convPrecomp_truncation`) and the
  Verschiebung (`TauCeti.WittGroup.toAdd_primitiveMulEquiv_convPrecomp_verschiebung`) between the
  Witt groups.
* `TauCeti.WittGroup.verschiebung_mem_primitive_iff`: a Witt vector is primitive exactly when its
  Verschiebung is.
* `TauCeti.WittGroup.mem_primitive_one_iff`: in length one, primitive Witt vectors are primitive
  elements.
* `TauCeti.WittGroup.primitive_eq_bot`, `TauCeti.WittGroup.primitive_monoidAlgebra`: the vanishing
  statements above.
* `TauCeti.WittGroup.map_includeLeft_add_map_includeRight_of_mem_primitive`: a homomorphism
  `G × G' → W_n` is the sum of its restrictions to the factors.

## References

* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §§22–23,
  <https://people.math.ethz.ch/~pink/ftp/FGS/CompleteNotes.pdf>.
* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Mathematics 302, Springer,
  1972, Chapter III, §§3 and 5.
-/

public section

noncomputable section

open MvPolynomial WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open TruncatedWittVector (map mk)
open TauCeti.Bialgebra.TensorProduct (projectLeft projectRight)
open scoped TensorProduct

namespace TauCeti

namespace WittGroup

universe u v w

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (R : Type u) [CommRing R]
  (H : Type v) [CommRing H] [Bialgebra R H]

/-- The **primitive Witt vectors** of length `n` of a commutative bialgebra `H` over `R`: the
Witt vectors `x ∈ W_n(H)` with `Δ(x) = x ⊗ 1 + 1 ⊗ x` in `W_n(H ⊗[R] H)`. If `H` is the coordinate
algebra of an affine group `G`, these are the homomorphisms `G → W_n`
(`TauCeti.WittGroup.primitiveMulEquiv`). -/
def primitive : AddSubgroup (TruncatedWittVector p n H) :=
  (map n (Bialgebra.comulAlgHom R H : H →+* H ⊗[R] H)).toAddMonoidHom.eqLocus
    ((map n ((includeLeft : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)).toAddMonoidHom +
      (map n ((includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)).toAddMonoidHom)

variable {p n R H} {K : Type w} [CommRing K] [Bialgebra R K] {x : TruncatedWittVector p n H}

/-- The defining equation `Δ(x) = x ⊗ 1 + 1 ⊗ x` of a primitive Witt vector. -/
theorem mem_primitive_iff :
    x ∈ primitive p n R H ↔
      map n (Bialgebra.comulAlgHom R H : H →+* H ⊗[R] H) x =
        map n ((includeLeft : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H) x +
          map n ((includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H) x :=
  Iff.rfl

/-- A Witt vector `x` is primitive exactly when the comultiplications of its coordinates `xᵢ` are
the coordinates of the sum of the Witt vectors `(xⱼ ⊗ 1)ⱼ` and `(1 ⊗ xⱼ)ⱼ`. -/
theorem mem_primitive_iff_comul_coeff :
    x ∈ primitive p n R H ↔ ∀ i, Coalgebra.comul (R := R) (x.coeff i) =
      (mk p (fun j ↦ x.coeff j ⊗ₜ[R] (1 : H)) +
        mk p (fun j ↦ (1 : H) ⊗ₜ[R] x.coeff j)).coeff i := by
  have h₁ : map n ((includeLeft : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H) x =
      mk p (fun j ↦ x.coeff j ⊗ₜ[R] (1 : H)) := by ext; simp
  have h₂ : map n ((includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H) x =
      mk p (fun j ↦ (1 : H) ⊗ₜ[R] x.coeff j) := by ext; simp
  rw [mem_primitive_iff, h₁, h₂, TruncatedWittVector.ext_iff]
  simp

/-- A primitive Witt vector `x` over `H` is additive on pairs of points: for an algebra map `g` out
of `H ⊗[R] H`, with restrictions `g₁` and `g₂` to the two factors, `(g ∘ Δ)(x) = g₁(x) + g₂(x)`. -/
theorem map_comp_comulAlgHom_of_mem_primitive {B : Type*} [CommRing B] [Algebra R B]
    (hx : x ∈ primitive p n R H) (g : H ⊗[R] H →ₐ[R] B) :
    map n (g.comp (Bialgebra.comulAlgHom R H) : H →+* B) x =
      map n (g.comp includeLeft : H →+* B) x + map n (g.comp includeRight : H →+* B) x := by
  simp only [AlgHom.comp_toRingHom, TruncatedWittVector.map_comp, RingHom.comp_apply,
    mem_primitive_iff.1 hx, map_add]

/-- The coordinates of a primitive Witt vector have counit zero: a homomorphism `G → W_n` sends
the unit to zero. -/
theorem counit_coeff_eq_zero_of_mem_primitive (hx : x ∈ primitive p n R H) (i : Fin n) :
    Coalgebra.counit (R := R) (x.coeff i) = 0 := by
  -- Apply `id ⊗ ε` to `Δ(x) = x ⊗ 1 + 1 ⊗ x`.
  have h := map_comp_comulAlgHom_of_mem_primitive hx (projectLeft (R := R) (H₂ := H)).toAlgHom
  have h₁ : (projectLeft (R := R) (H₂ := H)).toAlgHom.comp (Bialgebra.comulAlgHom R H) =
      AlgHom.id R H := AlgHom.ext Bialgebra.TensorProduct.projectLeft_comul
  have h₂ : (projectLeft (R := R) (H₂ := H)).toAlgHom.comp includeLeft = AlgHom.id R H := by
    ext; simp
  rw [h₁, h₂, AlgHom.id_toRingHom, TruncatedWittVector.map_id, RingHom.id_apply, left_eq_add] at h
  refine Bialgebra.algebraMap_injective (R := R) H ?_
  simpa [Algebra.algebraMap_eq_smul_one] using congrArg (·.coeff i) h

/-! ### Homomorphisms to the Witt group -/

/-- The algebra map out of the coordinate algebra of `W_n` given by a Witt vector `x` over a
commutative bialgebra is compatible with the comultiplications exactly when `x` is primitive. -/
theorem map_comp_comulAlgHom_pointsMulEquiv_symm_iff :
    (Algebra.TensorProduct.map (pointsMulEquiv.symm (.ofAdd x)).ofConv
        (pointsMulEquiv.symm (.ofAdd x)).ofConv).comp
        (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p n R)) =
      (Bialgebra.comulAlgHom R H).comp (pointsMulEquiv.symm (.ofAdd x)).ofConv ↔
    x ∈ primitive p n R H := by
  rw [map_comp_comulAlgHom_iff_coeff_add, mem_primitive_iff_comul_coeff]
  simp [eq_comm]

/-- **Primitive Witt vectors are homomorphisms to the Witt group.** For a commutative bialgebra
`H` over `R`, the convolution group of bialgebra homomorphisms from the coordinate algebra of
`W_n` to `H` is the group of primitive Witt vectors of length `n` over `H`: a homomorphism
corresponds to the Witt vector of its values on the coordinates `X₀, …, X_{n-1}`. Contravariantly,
for `H` the coordinate algebra of an affine group `G`, this is the group `Hom(G, W_n)`. -/
def primitiveMulEquiv :
    WithConv (coordinateHopfAlgebra p n R →ₐc[R] H) ≃* Multiplicative (primitive p n R H) where
  toFun F := .ofAdd ⟨(pointsMulEquiv (BialgHom.convToAlgHom R H _ F)).toAdd, by
    rw [← map_comp_comulAlgHom_pointsMulEquiv_symm_iff, ofAdd_toAdd, MulEquiv.symm_apply_apply]
    simp⟩
  invFun x := toConv <| BialgHom.ofAlgHom (pointsMulEquiv.symm (.ofAdd x.toAdd.val)).ofConv
    (coordinateHopfAlgebra_algHom_ext p n R fun i ↦ by
      simp [counit_coeff_eq_zero_of_mem_primitive x.toAdd.property])
    (map_comp_comulAlgHom_pointsMulEquiv_symm_iff.2 x.toAdd.property)
  left_inv F := by
    refine BialgHom.convToAlgHom_injective (WithConv.ofConv_injective ?_)
    exact coordinateHopfAlgebra_algHom_ext p n R fun i ↦ by simp
  right_inv x := by
    refine Multiplicative.toAdd.injective (Subtype.ext (TruncatedWittVector.ext fun i ↦ ?_))
    simp
  map_mul' F G := by
    rw [← ofAdd_add]
    simp only [map_mul, toAdd_mul, AddMemClass.mk_add_mk]

/-- The coordinates of the primitive Witt vector of a homomorphism are its values on the
coordinates `X₀, …, X_{n-1}` of `W_n`. -/
@[simp]
theorem coeff_toAdd_primitiveMulEquiv (F : WithConv (coordinateHopfAlgebra p n R →ₐc[R] H))
    (i : Fin n) :
    ((primitiveMulEquiv F).toAdd : TruncatedWittVector p n H).coeff i =
      F.ofConv (coordinateAlgEquiv p n R (X i)) := by
  simp [primitiveMulEquiv]

/-- The homomorphism given by a primitive Witt vector `x` sends the coordinate `X_i` of `W_n` to
the `i`-th coordinate of `x`. -/
@[simp]
theorem ofConv_primitiveMulEquiv_symm_apply_coordinate (x : Multiplicative (primitive p n R H))
    (i : Fin n) :
    (primitiveMulEquiv.symm x).ofConv (coordinateAlgEquiv p n R (X i)) =
      (x.toAdd : TruncatedWittVector p n H).coeff i := by
  rw [← coeff_toAdd_primitiveMulEquiv, MulEquiv.apply_symm_apply]

/-! ### Functoriality -/

/-- A homomorphism of bialgebras maps primitive Witt vectors to primitive Witt vectors. -/
theorem map_mem_primitive (f : H →ₐc[R] K) (hx : x ∈ primitive p n R H) :
    map n ((f : H →ₐ[R] K) : H →+* K) x ∈ primitive p n R K := by
  have h := map_comp_comulAlgHom_of_mem_primitive hx
    (Algebra.TensorProduct.map (f : H →ₐ[R] K) (f : H →ₐ[R] K))
  rw [BialgHom.map_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight] at h
  simpa only [mem_primitive_iff, AlgHom.comp_toRingHom, TruncatedWittVector.map_comp,
    RingHom.comp_apply] using h

/-- The identification of homomorphisms to `W_n` with primitive Witt vectors is natural:
post-composing with a bialgebra homomorphism `f : H → K`, that is, restricting a homomorphism
`G → W_n` along the homomorphism of affine monoid schemes given by `f`, changes the coefficients of
its Witt vector along `f`. If `H` and `K` are Hopf algebras, this is a homomorphism of affine group
schemes. -/
theorem toAdd_primitiveMulEquiv_convPostcomp (f : H →ₐc[R] K)
    (F : WithConv (coordinateHopfAlgebra p n R →ₐc[R] H)) :
    ((primitiveMulEquiv (BialgHom.convPostcomp _ f F)).toAdd : TruncatedWittVector p n K) =
      map n ((f : H →ₐ[R] K) : H →+* K) (primitiveMulEquiv F).toAdd := by
  simpa [primitiveMulEquiv, BialgHom.comp_toAlgHom] using congrArg Multiplicative.toAdd
    (pointsMulEquiv_mapValue (f : H →ₐ[R] K) (BialgHom.convToAlgHom R H _ F))

/-! ### Truncation and Verschiebung -/

/-- Truncation maps primitive Witt vectors to primitive Witt vectors. -/
theorem truncate_mem_primitive {m : ℕ} (h : m ≤ n) (hx : x ∈ primitive p n R H) :
    TruncatedWittVector.truncate h x ∈ primitive p m R H := by
  rw [mem_primitive_iff] at hx ⊢
  simp only [TruncatedWittVector.map_truncate, hx, map_add]

/-- The Verschiebung of a Witt vector is primitive exactly when the Witt vector is. -/
@[simp]
theorem verschiebung_mem_primitive_iff :
    TruncatedWittVector.verschiebung n x ∈ primitive p (n + 1) R H ↔ x ∈ primitive p n R H := by
  simp only [mem_primitive_iff, TruncatedWittVector.map_verschiebung, ← map_add,
    (TruncatedWittVector.verschiebung_injective n).eq_iff]

/-- Composing a homomorphism `G → W_m` with the truncation `W_m → W_n` truncates its Witt
vector. -/
theorem toAdd_primitiveMulEquiv_convPrecomp_truncation {m : ℕ} (h : n ≤ m)
    (F : WithConv (coordinateHopfAlgebra p m R →ₐc[R] H)) :
    ((primitiveMulEquiv (BialgHom.convPrecomp H (truncation p R h).hom F)).toAdd :
        TruncatedWittVector p n H) =
      TruncatedWittVector.truncate h (primitiveMulEquiv F).toAdd := by
  simpa [primitiveMulEquiv, BialgHom.comp_toAlgHom] using
    toAdd_pointsMulEquiv_mapDomain_truncation p R h (BialgHom.convToAlgHom R H _ F)

/-- Composing a homomorphism `G → W_n` with the Verschiebung `W_n → W_{n+1}` applies the
Verschiebung to its Witt vector. -/
theorem toAdd_primitiveMulEquiv_convPrecomp_verschiebung
    (F : WithConv (coordinateHopfAlgebra p n R →ₐc[R] H)) :
    ((primitiveMulEquiv (BialgHom.convPrecomp H (verschiebung p R n).hom F)).toAdd :
        TruncatedWittVector p (n + 1) H) =
      TruncatedWittVector.verschiebung n (primitiveMulEquiv F).toAdd := by
  simpa [primitiveMulEquiv, BialgHom.comp_toAlgHom] using
    toAdd_pointsMulEquiv_mapDomain_verschiebung p R n (BialgHom.convToAlgHom R H _ F)

/-! ### The zeroth coordinate -/

/-- The zeroth coordinate of a primitive Witt vector is a primitive element. -/
theorem isPrimitiveElem_coeff_zero {x : TruncatedWittVector p (n + 1) H}
    (hx : x ∈ primitive p (n + 1) R H) : Bialgebra.IsPrimitiveElem R (x.coeff 0) := by
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, mem_primitive_iff_comul_coeff.1 hx,
    TruncatedWittVector.add_coeff_zero]
  simp [add_comm]

/-- A Witt vector of length one is primitive exactly when its coordinate is a primitive element:
homomorphisms `G → W_1 = 𝔾ₐ` are the primitive elements of the coordinate algebra of `G`. -/
@[simp]
theorem mem_primitive_one_iff {x : TruncatedWittVector p 1 H} :
    x ∈ primitive p 1 R H ↔ Bialgebra.IsPrimitiveElem R (x.coeff 0) := by
  refine ⟨isPrimitiveElem_coeff_zero, fun h ↦ mem_primitive_iff_comul_coeff.2 fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0, h.comul_eq_tmul_add_tmul, TruncatedWittVector.add_coeff_zero]
  simp [add_comm]

/-- A commutative bialgebra without nonzero primitive elements has no nonzero primitive Witt
vectors of any length: if an affine monoid scheme, for instance an affine group scheme, has no
nontrivial homomorphism to `𝔾ₐ`, then it has none to `W_n`. -/
theorem primitive_eq_bot (h : ∀ a : H, Bialgebra.IsPrimitiveElem R a → a = 0) :
    primitive p n R H = ⊥ := by
  rw [eq_bot_iff]
  induction n with
  | zero => exact fun x _ ↦ Subsingleton.elim _ _
  | succ n ih =>
    intro x hx
    obtain ⟨y, rfl⟩ := TruncatedWittVector.coeff_zero_eq_zero_iff_exists_verschiebung.1
      (h _ (isPrimitiveElem_coeff_zero hx))
    rw [(AddSubgroup.mem_bot).1 (ih (verschiebung_mem_primitive_iff.1 hx)), map_zero]
    exact zero_mem _

/-- The monoid algebra `R[M]` of a commutative monoid `M` has no nonzero primitive Witt vectors: the
affine monoid scheme `Spec R[M]` has no nontrivial homomorphisms to `W_n`. If `M` is a commutative
group, this says that **the diagonalizable group `D(M)` has no nontrivial homomorphisms to `W_n`**.
For instance `Hom(μ_p, W_n) = 0`. -/
@[simp]
theorem primitive_monoidAlgebra {M : Type*} [CommMonoid M] :
    primitive p n R (MonoidAlgebra R M) = ⊥ :=
  primitive_eq_bot fun _ ↦ MonoidAlgebra.isPrimitiveElem_iff.1

/-! ### Products -/

/-- **Homomorphisms from a product.** A primitive Witt vector over `H ⊗[R] K` is the sum of its
images under the projections to `H` and `K`: a homomorphism `G × G' → W_n` is the sum of its
restrictions to the two factors. -/
theorem map_includeLeft_add_map_includeRight_of_mem_primitive
    {x : TruncatedWittVector p n (H ⊗[R] K)} (hx : x ∈ primitive p n R (H ⊗[R] K)) :
    map n ((includeLeft : H →ₐ[R] H ⊗[R] K) : H →+* H ⊗[R] K)
        (map n ((projectLeft (R := R) (H₁ := H) (H₂ := K)).toAlgHom : H ⊗[R] K →+* H) x) +
      map n ((includeRight : K →ₐ[R] H ⊗[R] K) : K →+* H ⊗[R] K)
        (map n ((projectRight (R := R) (H₁ := H) (H₂ := K)).toAlgHom : H ⊗[R] K →+* K) x) =
      x := by
  -- Decompose the homomorphism `φ` given by `x` at the tautological point of the product.
  let φ := (primitiveMulEquiv.symm (.ofAdd (⟨x, hx⟩ : primitive p n R (H ⊗[R] K)))).ofConv
  have h := congrArg (fun F ↦ (pointsMulEquiv F).toAdd) <|
    AffineGroup.Product.mapDomain_projectLeft_mul_projectRight φ (toConv (AlgHom.id R (H ⊗[R] K)))
  rw [map_mul, toAdd_mul] at h
  convert h <;> ext <;> simp [φ]

end WittGroup

end TauCeti
