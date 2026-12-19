/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Logarithm
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The coordinate ring of a unipotent group in characteristic zero

Let `G` be a unipotent affine group over a field `k` of characteristic zero, with coordinate Hopf
algebra `H`, and let `ω` be its cotangent space at the identity, the augmentation ideal of `H`
modulo its square. The symmetric algebra of `ω` is the coordinate ring of the Lie algebra of `G`
regarded as a scheme, the scheme `TauCeti.lieAlgebraScheme` of tangent vectors: its points with
values in a commutative `k`-algebra `A` are the linear maps `ω → A`, that is, the `A`-valued
tangent vectors of `G` at the identity.

The exponential bijections `Lie(G)(A) ≃ G(A)` of
`TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv` are natural in `A`, so they are induced
by one isomorphism of `k`-algebras

```text
H ≃ Sym(ω),
```

the comorphism of the exponential `exp : Lie(G) → G`; its inverse is the comorphism of the
logarithm `log : G → Lie(G)`. So the exponential and the logarithm are inverse isomorphisms of
affine schemes between `G` and its Lie algebra, which is the form of Milne's Proposition 14.32 for
schemes. In particular the coordinate ring of a unipotent group in characteristic zero is a
symmetric algebra. No matrix realization of `G` enters, and `G` need not be of finite type.

The isomorphism is natural in `G`: for a homomorphism of unipotent groups, the exponentials
intertwine it with the linear map of Lie algebras that is its differential. This covers closed
subgroups, quotients, and automorphisms such as conjugation by a rational point. To first order
the exponential is the identity of the Lie algebra: at a point `s • f` with `s * s = 0` it takes
the value `ε + s f`.

The exponential is an isomorphism of schemes, and in general not of groups. When `G` is
commutative, it is an isomorphism of bialgebras onto the symmetric bialgebra of `ω`, whose
generators are primitive, so `G` is isomorphic to the vector group of its Lie algebra. For a
commutative unipotent group of finite type,
`TauCeti.HopfAlgebra.symmetricAlgebraPrimitiveBialgEquiv` describes `H` as the symmetric algebra
of its primitive elements; the isomorphism here is the exponential, it has the cotangent space as
its source of generators, and it needs no finiteness.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.expCoordinateAlgEquiv`: the isomorphism `H ≃ₐ[k] Sym(ω)`.
* `TauCeti.unipotentCommHopfAlgProperty.coe_expCoordinateAlgEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.coe_expCoordinateAlgEquiv_symm`: it is the exponential of
  the universal tangent vector, and its inverse is given on generators by the logarithm of the
  universal point.
* `TauCeti.unipotentCommHopfAlgProperty.lift_expCoordinateAlgEquiv_apply`: composing it with the
  point `f` of the Lie algebra gives the exponential of `f`.
* `TauCeti.unipotentCommHopfAlgProperty.lift_cotangentLinearEquiv_symm_expValuePointEquiv_symm`:
  composing its inverse with a point `g` of `G` gives the logarithm of `g`.
* `TauCeti.unipotentCommHopfAlgProperty.lift_expCoordinateAlgEquiv_apply_eq_expPointEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.lift_cotangentLinearEquiv_symm_expPointEquiv_symm`: on
  rational points it induces the bijection `TauCeti.unipotentCommHopfAlgProperty.expPointEquiv`.
* `TauCeti.unipotentCommHopfAlgProperty.lift_smul_expCoordinateAlgEquiv_apply_of_mul_self_eq_zero`:
  the derivative of the exponential at the origin is the identity.
* `TauCeti.unipotentCommHopfAlgProperty.map_cotangentSpaceMap_expCoordinateAlgEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.expCoordinateAlgEquiv_symm_map_cotangentSpaceMap`:
  naturality of the exponential and of the logarithm in the group.
* `TauCeti.unipotentCommHopfAlgProperty.expCoordinateBialgEquiv`: for a commutative unipotent
  group, the isomorphism of bialgebras `H ≃ₐc[k] Sym(ω)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.d, Proposition 14.32.
-/

public section

open WithConv TensorProduct

namespace TauCeti

universe u v w x

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

section Universal

variable {A : Type w} [CommRing A] [Algebra k A] [Algebra ℚ (A ⊗[k] H)]

/-- The exponential of an `A`-valued tangent vector, given by the functional `f` on the cotangent
space, is the exponential of the universal tangent vector followed by the point `f` of the
symmetric algebra. -/
private theorem lift_comp_ofConv_expValuePointEquiv
    [Algebra ℚ (SymmetricAlgebra k (Bialgebra.CotangentSpace k H) ⊗[k] H)]
    (f : Bialgebra.CotangentSpace k H →ₗ[k] A) :
    (SymmetricAlgebra.lift f).comp
        (expValuePointEquiv hH (SymmetricAlgebra k (Bialgebra.CotangentSpace k H))
          (Derivation.cotangentLinearEquiv (SymmetricAlgebra.ι k _))).ofConv =
      (expValuePointEquiv hH A (Derivation.cotangentLinearEquiv f)).ofConv := by
  have hf : (SymmetricAlgebra.lift f).toLinearMap ∘ₗ SymmetricAlgebra.ι k _ = f :=
    LinearMap.ext fun x ↦ SymmetricAlgebra.lift_ι_apply f x
  rw [← ofConv_toConv ((SymmetricAlgebra.lift f).comp _), ← AlgHom.mapValue_apply,
    mapValue_expValuePointEquiv, Derivation.mapValue_cotangentLinearEquiv, hf]

/-- The logarithm of an `A`-point `g` is, as a point of the symmetric algebra of the cotangent
space, the logarithm of the universal point followed by `g`. -/
private theorem comp_lift_cotangentLinearEquiv_symm [Algebra ℚ (H ⊗[k] H)]
    (g : WithConv (H →ₐ[k] A)) :
    g.ofConv.comp (SymmetricAlgebra.lift (Derivation.cotangentLinearEquiv.symm
        ((expValuePointEquiv hH H).symm (toConv (AlgHom.id k H))))) =
      SymmetricAlgebra.lift
        (Derivation.cotangentLinearEquiv.symm ((expValuePointEquiv hH A).symm g)) := by
  have hg : Derivation.mapValue g.ofConv
      ((expValuePointEquiv hH H).symm (toConv (AlgHom.id k H))) =
        (expValuePointEquiv hH A).symm g := by
    rw [mapValue_expValuePointEquiv_symm, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
      toConv_ofConv]
  apply SymmetricAlgebra.algHom_ext
  ext x
  simp [← hg, Derivation.cotangentLinearEquiv_symm_mapValue]

end Universal

variable [CharZero k]

omit hH in
/-- Over a field `k` of characteristic zero, a tensor product of `k`-algebras is a `ℚ`-algebra
through `k`. The exponential on points in `A` needs this structure on `A ⊗[k] H`. -/
private noncomputable local instance algebraRatTensorProduct (A : Type w) (B : Type x)
    [Semiring A] [Algebra k A] [Semiring B] [Algebra k B] : Algebra ℚ (A ⊗[k] B) :=
  Algebra.compHom _ (algebraMap ℚ k)

/-- **The exponential coordinates of a unipotent group in characteristic zero.** For a unipotent
affine group `G` over a field `k` of characteristic zero, the coordinate ring of `G` is isomorphic
to the symmetric algebra of the cotangent space of `G` at the identity, the coordinate ring of the
Lie algebra of `G` as a scheme. The isomorphism is the comorphism of the exponential
`Lie(G) → G`, and its inverse is the comorphism of the logarithm `G → Lie(G)`: see
`TauCeti.unipotentCommHopfAlgProperty.lift_expCoordinateAlgEquiv_apply` and
`TauCeti.unipotentCommHopfAlgProperty.lift_cotangentLinearEquiv_symm_expValuePointEquiv_symm`. -/
noncomputable def expCoordinateAlgEquiv :
    H ≃ₐ[k] SymmetricAlgebra k (Bialgebra.CotangentSpace k H) :=
  AlgEquiv.ofAlgHom
    (expValuePointEquiv hH _ (Derivation.cotangentLinearEquiv (SymmetricAlgebra.ι k _))).ofConv
    (SymmetricAlgebra.lift (Derivation.cotangentLinearEquiv.symm
      ((expValuePointEquiv hH H).symm (toConv (AlgHom.id k H)))))
    (by rw [comp_lift_cotangentLinearEquiv_symm, Equiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, SymmetricAlgebra.lift_ι])
    (by rw [lift_comp_ofConv_expValuePointEquiv, LinearEquiv.apply_symm_apply,
      Equiv.apply_symm_apply, ofConv_toConv])

/-- The exponential coordinates of a function on the unipotent group `G` are its value at the
exponential of the universal tangent vector, the tangent vector with values in the symmetric
algebra of the cotangent space given by the inclusion of the generators. -/
theorem coe_expCoordinateAlgEquiv
    [Algebra ℚ (SymmetricAlgebra k (Bialgebra.CotangentSpace k H) ⊗[k] H)] :
    ⇑(expCoordinateAlgEquiv hH) =
      (expValuePointEquiv hH _
        (Derivation.cotangentLinearEquiv (SymmetricAlgebra.ι k _))).ofConv := by
  -- Two `ℚ`-algebra structures on a ring are equal, so the one of the definition may be used.
  obtain rfl := Subsingleton.elim ‹Algebra ℚ (_ ⊗[k] H)› (algebraRatTensorProduct _ H)
  funext h
  rw [expCoordinateAlgEquiv, AlgEquiv.ofAlgHom_apply]

/-- The inverse of the exponential coordinates is the algebra map out of the symmetric algebra of
the cotangent space given on generators by the logarithm of the universal point of the unipotent
group `G`, the identity of its coordinate ring. -/
theorem coe_expCoordinateAlgEquiv_symm [Algebra ℚ (H ⊗[k] H)] :
    ⇑(expCoordinateAlgEquiv hH).symm =
      SymmetricAlgebra.lift (Derivation.cotangentLinearEquiv.symm
        ((expValuePointEquiv hH H).symm (toConv (AlgHom.id k H)))) := by
  -- Two `ℚ`-algebra structures on a ring are equal, so the one of the definition may be used.
  obtain rfl := Subsingleton.elim ‹Algebra ℚ (H ⊗[k] H)› (algebraRatTensorProduct H H)
  funext s
  rw [expCoordinateAlgEquiv, AlgEquiv.ofAlgHom_symm_apply]

section ValueAlgebra

variable {A : Type w} [CommRing A] [Algebra k A] [Algebra ℚ (A ⊗[k] H)]

/-- **The exponential coordinates induce the exponential on points.** A functional `f` on the
cotangent space with values in a commutative `k`-algebra `A` is an `A`-point of the Lie algebra of
the unipotent group `G`, and an `A`-valued tangent vector of `G`. Evaluating the exponential
coordinates of a function `h` on `G` at this point gives the value of `h` at the exponential of
the tangent vector. -/
theorem lift_expCoordinateAlgEquiv_apply (f : Bialgebra.CotangentSpace k H →ₗ[k] A) (h : H) :
    SymmetricAlgebra.lift f (expCoordinateAlgEquiv hH h) =
      (expValuePointEquiv hH A (Derivation.cotangentLinearEquiv f)).ofConv h := by
  rw [coe_expCoordinateAlgEquiv, ← AlgHom.comp_apply, lift_comp_ofConv_expValuePointEquiv]

/-- **The inverse of the exponential coordinates induces the logarithm on points.** The value at
the logarithm of an `A`-point `g` of the unipotent group `G`, an `A`-point of the Lie algebra of
`G`, of a function `s` on the Lie algebra is the value of `g` at the function of `G` with
exponential coordinates `s`. -/
theorem lift_cotangentLinearEquiv_symm_expValuePointEquiv_symm (g : WithConv (H →ₐ[k] A))
    (s : SymmetricAlgebra k (Bialgebra.CotangentSpace k H)) :
    SymmetricAlgebra.lift
        (Derivation.cotangentLinearEquiv.symm ((expValuePointEquiv hH A).symm g)) s =
      g.ofConv ((expCoordinateAlgEquiv hH).symm s) := by
  rw [coe_expCoordinateAlgEquiv_symm, ← AlgHom.comp_apply, comp_lift_cotangentLinearEquiv_symm]

end ValueAlgebra

/-- The exponential sends the origin of the Lie algebra to the identity of the group: the
exponential coordinates of a function `h` have constant term the value of `h` at the identity. -/
@[simp]
theorem algebraMapInv_expCoordinateAlgEquiv (h : H) :
    SymmetricAlgebra.algebraMapInv (expCoordinateAlgEquiv hH h) = Coalgebra.counit (R := k) h := by
  -- The constant term is the value at the origin, the zero functional on the cotangent space.
  have h0 : (SymmetricAlgebra.algebraMapInv :
      SymmetricAlgebra k (Bialgebra.CotangentSpace k H) →ₐ[k] k) = SymmetricAlgebra.lift 0 :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by simp [SymmetricAlgebra.algebraMapInv_ι])
  rw [h0, lift_expCoordinateAlgEquiv_apply, LinearEquiv.map_zero, expValuePointEquiv_zero]
  simp

/-- **The derivative of the exponential at the origin is the identity.** For `s` in a commutative
`k`-algebra `A` with `s * s = 0` and a functional `f` on the cotangent space with values in `A`,
the exponential coordinates of a function `h` take at the point `s • f` of the Lie algebra the
value `ε h + s * f [h - ε h]`, the value of `h` at the first-order point `ε + s f` of the group. -/
theorem lift_smul_expCoordinateAlgEquiv_apply_of_mul_self_eq_zero {A : Type w} [CommRing A]
    [Algebra k A] {s : A} (hs : s * s = 0) (f : Bialgebra.CotangentSpace k H →ₗ[k] A) (h : H) :
    SymmetricAlgebra.lift (s • f) (expCoordinateAlgEquiv hH h) =
      algebraMap k A (Coalgebra.counit (R := k) h) + s * f (Bialgebra.cotangentMap k H h) := by
  rw [lift_expCoordinateAlgEquiv_apply, map_smul,
    expValuePointEquiv_smul_apply_of_mul_self_eq_zero hH hs,
    Derivation.algEquivSelf_cotangentLinearEquiv_apply]

section Rational

variable [Algebra ℚ H]

/-- **The exponential coordinates induce the exponential on rational points.** Evaluating the
exponential coordinates of a function `h` on the unipotent group `G` at a functional `f` on the
cotangent space, a rational point of the Lie algebra of `G`, gives the value of `h` at the
exponential of the tangent vector `f`. -/
theorem lift_expCoordinateAlgEquiv_apply_eq_expPointEquiv
    (f : Bialgebra.CotangentSpace k H →ₗ[k] k) (h : H) :
    SymmetricAlgebra.lift f (expCoordinateAlgEquiv hH h) =
      (expPointEquiv hH (Derivation.cotangentLinearEquiv f)).ofConv h := by
  rw [lift_expCoordinateAlgEquiv_apply, expValuePointEquiv_self]

/-- **The inverse of the exponential coordinates induces the logarithm on rational points.** The
value at the logarithm of a rational point `g` of the unipotent group `G` of a function `s` on the
Lie algebra is the value of `g` at the function of `G` with exponential coordinates `s`. -/
theorem lift_cotangentLinearEquiv_symm_expPointEquiv_symm (g : WithConv (H →ₐ[k] k))
    (s : SymmetricAlgebra k (Bialgebra.CotangentSpace k H)) :
    SymmetricAlgebra.lift (Derivation.cotangentLinearEquiv.symm ((expPointEquiv hH).symm g)) s =
      g.ofConv ((expCoordinateAlgEquiv hH).symm s) := by
  rw [← lift_cotangentLinearEquiv_symm_expValuePointEquiv_symm, expValuePointEquiv_self]

end Rational

section Naturality

variable {K : Type x} [CommRing K] [HopfAlgebra k K]
  (hK : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K)) (f : H →ₐc[k] K)

/-- **The exponential coordinates are natural in the group.** A homomorphism of unipotent groups
in characteristic zero, with comorphism `f`, intertwines the exponentials with its differential,
the linear map of Lie algebras whose comorphism is the map of symmetric algebras induced by the
cotangent map of `f`: `f ∘ exp = exp ∘ df` as morphisms of schemes. -/
theorem map_cotangentSpaceMap_expCoordinateAlgEquiv (h : H) :
    SymmetricAlgebra.map k (Bialgebra.cotangentSpaceMap f) (expCoordinateAlgEquiv hH h) =
      expCoordinateAlgEquiv hK (f h) := by
  calc SymmetricAlgebra.map k (Bialgebra.cotangentSpaceMap f) (expCoordinateAlgEquiv hH h)
    _ = SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ Bialgebra.cotangentSpaceMap f)
          (expCoordinateAlgEquiv hH h) := by
      rw [← SymmetricAlgebra.lift_map_apply, SymmetricAlgebra.lift_ι, AlgHom.id_apply]
    _ = (expValuePointEquiv hK _
          (Derivation.cotangentLinearEquiv (SymmetricAlgebra.ι k _))).ofConv (f h) := by
      rw [lift_expCoordinateAlgEquiv_apply, Derivation.cotangentLinearEquiv_comp_cotangentSpaceMap,
        ← mapDomain_expValuePointEquiv hH hK, BialgHom.mapDomain_apply, ofConv_toConv,
        AlgHom.comp_apply, BialgHom.coe_toAlgHom]
    _ = expCoordinateAlgEquiv hK (f h) := by
      rw [← lift_expCoordinateAlgEquiv_apply, SymmetricAlgebra.lift_ι, AlgHom.id_apply]

/-- **The logarithm coordinates are natural in the group.** A homomorphism of unipotent groups in
characteristic zero, with comorphism `f`, intertwines the logarithms with its differential:
`df ∘ log = log ∘ f` as morphisms of schemes. -/
theorem expCoordinateAlgEquiv_symm_map_cotangentSpaceMap
    (s : SymmetricAlgebra k (Bialgebra.CotangentSpace k H)) :
    (expCoordinateAlgEquiv hK).symm (SymmetricAlgebra.map k (Bialgebra.cotangentSpaceMap f) s) =
      f ((expCoordinateAlgEquiv hH).symm s) := by
  rw [AlgEquiv.symm_apply_eq, ← map_cotangentSpaceMap_expCoordinateAlgEquiv hH hK,
    AlgEquiv.apply_symm_apply]

end Naturality

section Commutative

variable [Coalgebra.IsCocomm k H]

/-- For a commutative unipotent group, the exponential coordinates carry the comultiplication of
the group to that of the symmetric bialgebra of the cotangent space. -/
private theorem map_expCoordinateAlgEquiv_comp_comulAlgHom :
    (Algebra.TensorProduct.map (expCoordinateAlgEquiv hH : H →ₐ[k] _)
        (expCoordinateAlgEquiv hH : H →ₐ[k] _)).comp (Bialgebra.comulAlgHom k H) =
      (Bialgebra.comulAlgHom k (SymmetricAlgebra k (Bialgebra.CotangentSpace k H))).comp
        (expCoordinateAlgEquiv hH : H →ₐ[k] _) := by
  -- A point of the Lie algebra with values in the tensor square, composed with the exponential
  -- coordinates, is the exponential of the corresponding tangent vector.
  have key (φ : SymmetricAlgebra k (Bialgebra.CotangentSpace k H) →ₐ[k]
      SymmetricAlgebra k (Bialgebra.CotangentSpace k H) ⊗[k]
        SymmetricAlgebra k (Bialgebra.CotangentSpace k H)) :
      toConv (φ.comp (expCoordinateAlgEquiv hH : H →ₐ[k] _)) =
        expValuePointEquiv hH _
          (Derivation.cotangentLinearEquiv (φ.toLinearMap ∘ₗ SymmetricAlgebra.ι k _)) := by
    apply WithConv.ofConv_injective
    ext h
    rw [← lift_expCoordinateAlgEquiv_apply, ← SymmetricAlgebra.lift_symm_apply,
      Equiv.apply_symm_apply, ofConv_toConv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  -- The comultiplication of the symmetric bialgebra is the sum of the two inclusions on
  -- generators, and the exponential of a sum of commuting tangent vectors is the product.
  apply WithConv.toConv_injective
  rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, key, key, key,
    ← expValuePointEquiv_add_of_lie_eq_zero hH (trivial_lie_zero _ _ _ _), ← map_add]
  congr 2
  ext x
  simp

/-- **A commutative unipotent group in characteristic zero is the vector group of its Lie
algebra.** For a commutative unipotent affine group `G` over a field `k` of characteristic zero,
the exponential coordinates are an isomorphism of bialgebras from the coordinate ring of `G` onto
the symmetric bialgebra of the cotangent space of `G` at the identity, in which the generators are
primitive. No finiteness of `G` is assumed. -/
noncomputable def expCoordinateBialgEquiv :
    H ≃ₐc[k] SymmetricAlgebra k (Bialgebra.CotangentSpace k H) :=
  BialgEquiv.ofAlgEquiv (expCoordinateAlgEquiv hH)
    (AlgHom.ext fun h ↦ by simp)
    (map_expCoordinateAlgEquiv_comp_comulAlgHom hH)

/-- The isomorphism of bialgebras of a commutative unipotent group is given by its exponential
coordinates. -/
@[simp]
theorem expCoordinateBialgEquiv_apply (h : H) :
    expCoordinateBialgEquiv hH h = expCoordinateAlgEquiv hH h :=
  (rfl)

/-- The inverse of the isomorphism of bialgebras of a commutative unipotent group is the inverse
of its exponential coordinates. -/
@[simp]
theorem expCoordinateBialgEquiv_symm_apply
    (s : SymmetricAlgebra k (Bialgebra.CotangentSpace k H)) :
    (expCoordinateBialgEquiv hH).symm s = (expCoordinateAlgEquiv hH).symm s :=
  (rfl)

end Commutative

end unipotentCommHopfAlgProperty

end TauCeti
