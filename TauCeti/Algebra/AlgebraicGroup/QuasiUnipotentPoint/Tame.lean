/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuasiUnipotentPoint.Monodromy
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Uniqueness

/-!
# Weil–Deligne data of the tame group with values in an affine group

Let `H` be a commutative Hopf algebra over `R` which is a `ℚ`-algebra, the coordinate ring of an
affine group `G`, and let `θ` be an endomorphism of `G`. A *tame pair* consists of points `u` and
`F` of `G` with

```text
F * θ u = u ^ q * F.
```

If `θ` is an automorphism, this is a crossed cocycle with values in `G` on the discrete tame group,
with generators `τ` and `F` and the relation `F * τ * F⁻¹ = τ ^ q`, where `τ` acts trivially and `F`
acts by `θ` (`TauCeti.CrossedCocycle.tameEquiv`).

The tame pairs with `u` quasi-unipotent correspond to the triples `(u₀, F, N)` where `(u₀, F)` is a
tame pair, `u₀` has finite order, and `N` is a tangent vector at the identity with locally nilpotent
invariant vector field such that

```text
Ad(u₀) N = N   and   Ad(F) (dθ N) = q • N.
```

Here `N` is the monodromy operator of `u` and `u = u₀ * exp N`. These triples are the Weil–Deligne
parameters of the tame group with values in `G`, in terms of the generators. The base ring may be
nonreduced, and no faithful representation is chosen. For `θ = 1` and the units of a `ℚ`-algebra the
analogous statement is `TauCeti.tamePairEquiv`; as there, `F` is an arithmetic Frobenius element.

## Main declarations

* `TauCeti.HopfAlgebra.IsQuasiUnipotentTamePair`: tame pairs with `u` quasi-unipotent.
* `TauCeti.HopfAlgebra.IsTameWeilDeligneTriple`: the triples `(u₀, F, N)`.
* `TauCeti.HopfAlgebra.tamePairEquiv`: the correspondence.
* `TauCeti.HopfAlgebra.tamePairEquiv_conj`: it is equivariant for the change of a cocycle by a
  coboundary, `h • (u, F) = (h * u * h⁻¹, h * F * (θ h)⁻¹)`.
* `BialgHom.tamePairEquiv_map`: it is natural in the group.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.5.
-/

public section

open WithConv TauCeti.Bialgebra

namespace TauCeti.HopfAlgebra

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K] [_root_.HopfAlgebra R H]
  [_root_.HopfAlgebra R K]

section Pair

variable {θ : H →ₐc[R] H} {q : ℕ}

/-- **Quasi-unipotent tame pairs**: points `(u, F)` with `F * θ u = u ^ q * F` and `u`
quasi-unipotent. -/
structure IsQuasiUnipotentTamePair (θ : H →ₐc[R] H) (q : ℕ)
    (z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) : Prop where
  /-- The twisted tame relation. -/
  mul_mapDomain : z.2 * BialgHom.mapDomain θ z.1 = z.1 ^ q * z.2
  /-- The value at the generator of tame inertia is quasi-unipotent. -/
  isQuasiUnipotentPoint : IsQuasiUnipotentPoint z.1

/-- **Weil–Deligne triples of the tame group with values in an affine group**: a tame pair
`(u₀, F)` with `u₀` of finite order, and a tangent vector `N` with locally nilpotent invariant
vector field, fixed by `Ad(u₀)` and with `Ad(F) (dθ N) = q • N`. -/
structure IsTameWeilDeligneTriple (θ : H →ₐc[R] H) (q : ℕ)
    (z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
      Derivation R H (CounitAlgebra R H R)) : Prop where
  /-- The twisted tame relation. -/
  mul_mapDomain : z.1.2 * BialgHom.mapDomain θ z.1.1 = z.1.1 ^ q * z.1.2
  /-- The inertial part has finite order. -/
  isOfFinOrder : IsOfFinOrder z.1.1
  /-- The invariant vector field of the monodromy operator is locally nilpotent. -/
  exists_iterate_eq_zero : ∀ x, ∃ n, (leftInvariantDerivation z.2)^[n] x = 0
  /-- The inertial part fixes the monodromy operator. -/
  derivationComp_inertia :
    derivationComp (pointConjugationBialgEquiv z.1.1).toBialgHom z.2 = z.2
  /-- Frobenius scales the monodromy operator by `q`. -/
  derivationComp_frobenius :
    derivationComp (pointConjugationBialgEquiv z.1.2).toBialgHom (derivationComp θ z.2) = q • z.2

/-- The twisted tame relation is preserved by changing a cocycle by a coboundary. -/
private theorem conj_mul_mapDomain {u F : WithConv (H →ₐ[R] R)}
    (huF : F * BialgHom.mapDomain θ u = u ^ q * F) (h : WithConv (H →ₐ[R] R)) :
    h * F * (BialgHom.mapDomain θ h)⁻¹ * BialgHom.mapDomain θ (h * u * h⁻¹) =
      (h * u * h⁻¹) ^ q * (h * F * (BialgHom.mapDomain θ h)⁻¹) := by
  calc _ = h * (F * BialgHom.mapDomain θ u) * (BialgHom.mapDomain θ h)⁻¹ := by
        simp only [map_mul, map_inv]; group
    _ = _ := by rw [huF, conj_pow]; group

/-- Changing a quasi-unipotent tame pair by a coboundary gives a quasi-unipotent tame pair. -/
theorem IsQuasiUnipotentTamePair.conj {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)}
    (hz : IsQuasiUnipotentTamePair θ q z) (h : WithConv (H →ₐ[R] R)) :
    IsQuasiUnipotentTamePair θ q
      (h * z.1 * h⁻¹, h * z.2 * (BialgHom.mapDomain θ h)⁻¹) :=
  ⟨conj_mul_mapDomain hz.mul_mapDomain h,
    (isQuasiUnipotentPoint_conj_iff h).mpr hz.isQuasiUnipotentPoint⟩

/-- The points maps of commuting squares of homomorphisms commute. -/
private theorem mapDomain_mapDomain_of_comp_eq {θ' : K →ₐc[R] K} {f : H →ₐc[R] K}
    (hf : θ'.comp f = f.comp θ) (u : WithConv (K →ₐ[R] R)) :
    BialgHom.mapDomain f (BialgHom.mapDomain θ' u) =
      BialgHom.mapDomain θ (BialgHom.mapDomain f u) := by
  simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] using
    congrArg (fun g : H →ₐc[R] K ↦ BialgHom.mapDomain (A := R) g u) hf

/-- The twisted tame relation is preserved by equivariant homomorphisms. -/
private theorem map_mul_mapDomain {θ' : K →ₐc[R] K} {f : H →ₐc[R] K}
    (hf : θ'.comp f = f.comp θ) {u F : WithConv (K →ₐ[R] R)}
    (huF : F * BialgHom.mapDomain θ' u = u ^ q * F) :
    BialgHom.mapDomain f F * BialgHom.mapDomain θ (BialgHom.mapDomain f u) =
      BialgHom.mapDomain f u ^ q * BialgHom.mapDomain f F := by
  rw [← mapDomain_mapDomain_of_comp_eq hf, ← map_mul, huF, map_mul, map_pow]

/-- An equivariant homomorphism of affine groups preserves quasi-unipotent tame pairs. -/
theorem IsQuasiUnipotentTamePair.map {θ' : K →ₐc[R] K}
    {z : WithConv (K →ₐ[R] R) × WithConv (K →ₐ[R] R)} (hz : IsQuasiUnipotentTamePair θ' q z)
    {f : H →ₐc[R] K} (hf : θ'.comp f = f.comp θ) :
    IsQuasiUnipotentTamePair θ q (BialgHom.mapDomain f z.1, BialgHom.mapDomain f z.2) :=
  ⟨map_mul_mapDomain hf hz.mul_mapDomain, hz.isQuasiUnipotentPoint.mapDomain f⟩

end Pair

section Equiv

variable [Algebra ℚ H] {θ : H →ₐc[R] H} {q : ℕ}

/-- **Frobenius scales a tangent vector exactly when its exponential satisfies the tame relation**:
`Ad(F) (dθ d) = q • d` if and only if `F * θ (exp d) = exp d ^ q * F`. -/
theorem derivationComp_derivationComp_eq_nsmul_iff {F : WithConv (H →ₐ[R] R)}
    {d : Derivation R H (CounitAlgebra R H R)}
    (hd : ∀ x, ∃ n, (leftInvariantDerivation d)^[n] x = 0) :
    derivationComp (pointConjugationBialgEquiv F).toBialgHom (derivationComp θ d) = q • d ↔
      F * BialgHom.mapDomain θ (toConv (expPoint d hd)) = toConv (expPoint d hd) ^ q * F := by
  have hθ := θ.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero d hd
  have hF := BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero
    (pointConjugationBialgEquiv F).toBialgHom _ hθ
  have hq : ∀ x, ∃ n, (leftInvariantDerivation (q • d))^[n] x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R]
    exact exists_iterate_leftInvariantDerivation_smul_eq_zero hd _
  rw [θ.mapDomain_toConv_expPoint d hd hθ, ← toConv_expPoint_nsmul d hd q hq,
    ← mul_inv_eq_iff_eq_mul, ← WithConv.toConv_expPoint_pointConjugation F _ hθ hF]
  refine ⟨fun h ↦ by simp only [h], fun h ↦ ?_⟩
  exact _root_.Derivation.eq_of_expPoint_eq _ _ hF hq (toConv_injective h)

/-- A quasi-unipotent tame pair decomposes into a Weil–Deligne triple. -/
theorem IsQuasiUnipotentTamePair.isTameWeilDeligneTriple
    {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)} (hz : IsQuasiUnipotentTamePair θ q z) :
    IsTameWeilDeligneTriple θ q ((finOrderPart z.1, z.2), monodromy z.1) := by
  -- The homomorphism `Ad(F) ∘ θ` sends `u` to `u ^ q`; both parts of `u` are natural.
  have hu := hz.isQuasiUnipotentPoint
  have h : z.2 * BialgHom.mapDomain θ z.1 * z.2⁻¹ = z.1 ^ q :=
    mul_inv_eq_iff_eq_mul.mpr hz.mul_mapDomain
  refine ⟨?_, isOfFinOrder_finOrderPart hu,
    exists_iterate_leftInvariantDerivation_monodromy_eq_zero _,
    derivationComp_pointConjugationBialgEquiv_finOrderPart_monodromy _, ?_⟩
  · rw [mapDomain_finOrderPart hu, ← mul_inv_eq_iff_eq_mul, ← finOrderPart_conj, h,
      finOrderPart_pow]
  · rw [derivationComp_monodromy hu, ← monodromy_conj, h, monodromy_pow]

section Triple

variable {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) × Derivation R H (CounitAlgebra R H R)}

/-- In a Weil–Deligne triple `(u₀, F, N)`, the point `u₀` commutes with `exp N`. -/
theorem IsTameWeilDeligneTriple.commute (hz : IsTameWeilDeligneTriple θ q z) :
    Commute z.1.1 (toConv (expPoint z.2 hz.exists_iterate_eq_zero)) :=
  (WithConv.commute_toConv_expPoint_iff _).mpr hz.derivationComp_inertia

/-- The point `u₀ * exp N` of a Weil–Deligne triple `(u₀, F, N)` gives a quasi-unipotent tame
pair. -/
theorem IsTameWeilDeligneTriple.isQuasiUnipotentTamePair
    (hz : IsTameWeilDeligneTriple θ q z) :
    IsQuasiUnipotentTamePair θ q
      (z.1.1 * toConv (expPoint z.2 hz.exists_iterate_eq_zero), z.1.2) := by
  refine ⟨?_, isQuasiUnipotentPoint_mul_toConv_expPoint hz.isOfFinOrder _ hz.commute⟩
  have hN := (derivationComp_derivationComp_eq_nsmul_iff hz.exists_iterate_eq_zero).mp
    hz.derivationComp_frobenius
  rw [map_mul, hz.commute.mul_pow]
  exact SemiconjBy.mul_right hz.mul_mapDomain hN

/-- The triple of the pair `(u₀ * exp N, F)` is `(u₀, F, N)`. -/
private theorem IsTameWeilDeligneTriple.decomposition (hz : IsTameWeilDeligneTriple θ q z) :
    ((finOrderPart (z.1.1 * toConv (expPoint z.2 hz.exists_iterate_eq_zero)), z.1.2),
      monodromy (z.1.1 * toConv (expPoint z.2 hz.exists_iterate_eq_zero))) = z :=
  Prod.ext (Prod.ext (finOrderPart_mul_toConv_expPoint hz.isOfFinOrder _ hz.commute) rfl)
    (monodromy_mul_toConv_expPoint hz.isOfFinOrder _ hz.commute)

end Triple

/-- **Weil–Deligne data of the tame group with values in an affine group.** Quasi-unipotent tame
pairs `(u, F)` correspond to Weil–Deligne triples `(u₀, F, N)`: `N` is the monodromy operator of
`u`, `u₀` is its part of finite order, and `u = u₀ * exp N`. -/
noncomputable def tamePairEquiv (θ : H →ₐc[R] H) (q : ℕ) :
    {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R) // IsQuasiUnipotentTamePair θ q z} ≃
      {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
        Derivation R H (CounitAlgebra R H R) // IsTameWeilDeligneTriple θ q z} where
  toFun z := ⟨((finOrderPart z.val.1, z.val.2), monodromy z.val.1),
    z.property.isTameWeilDeligneTriple⟩
  invFun z := ⟨(z.val.1.1 * toConv (expPoint z.val.2 z.property.exists_iterate_eq_zero),
    z.val.1.2), z.property.isQuasiUnipotentTamePair⟩
  left_inv _ := Subtype.ext (Prod.ext (finOrderPart_mul_toConv_expPoint_monodromy _ _) rfl)
  right_inv z := Subtype.ext z.property.decomposition

/-- The Weil–Deligne triple of a tame pair `(u, F)`: the part of finite order of `u`, the point `F`
and the monodromy operator of `u`. -/
@[simp]
theorem coe_tamePairEquiv_apply
    (z : {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R) // IsQuasiUnipotentTamePair θ q z}) :
    (tamePairEquiv θ q z).val = ((finOrderPart z.val.1, z.val.2), monodromy z.val.1) :=
  (rfl)

/-- The tame pair of a Weil–Deligne triple `(u₀, F, N)` is `(u₀ * exp N, F)`. -/
@[simp]
theorem coe_tamePairEquiv_symm_apply
    (z : {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
      Derivation R H (CounitAlgebra R H R) // IsTameWeilDeligneTriple θ q z}) :
    ((tamePairEquiv θ q).symm z).val =
      (z.val.1.1 * toConv (expPoint z.val.2 z.property.exists_iterate_eq_zero), z.val.1.2) :=
  (rfl)

/-- **The tame correspondence is equivariant for coboundaries**: replacing `(u, F)` by
`(h * u * h⁻¹, h * F * (θ h)⁻¹)` replaces `(u₀, F, N)` by
`(h * u₀ * h⁻¹, h * F * (θ h)⁻¹, Ad(h) N)`. -/
theorem tamePairEquiv_conj (h : WithConv (H →ₐ[R] R))
    (z : {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R) // IsQuasiUnipotentTamePair θ q z}) :
    (tamePairEquiv θ q ⟨_, z.property.conj h⟩).val =
      ((h * (tamePairEquiv θ q z).val.1.1 * h⁻¹,
        h * (tamePairEquiv θ q z).val.1.2 * (BialgHom.mapDomain θ h)⁻¹),
        derivationComp (pointConjugationBialgEquiv h).toBialgHom (tamePairEquiv θ q z).val.2) := by
  simp only [coe_tamePairEquiv_apply, finOrderPart_conj, monodromy_conj]

/-- Changing a Weil–Deligne triple by a coboundary gives a Weil–Deligne triple. -/
theorem IsTameWeilDeligneTriple.conj
    {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) × Derivation R H (CounitAlgebra R H R)}
    (hz : IsTameWeilDeligneTriple θ q z) (h : WithConv (H →ₐ[R] R)) :
    IsTameWeilDeligneTriple θ q
      ((h * z.1.1 * h⁻¹, h * z.1.2 * (BialgHom.mapDomain θ h)⁻¹),
        derivationComp (pointConjugationBialgEquiv h).toBialgHom z.2) := by
  have key := tamePairEquiv_conj h ((tamePairEquiv θ q).symm ⟨z, hz⟩)
  rw [Equiv.apply_symm_apply] at key
  exact key ▸ Subtype.property _

/-- **The tame correspondence is natural in the group**: an equivariant homomorphism `f` sends the
Weil–Deligne triple of a tame pair to that of its image, and acts on the monodromy operator by its
differential. -/
theorem _root_.BialgHom.tamePairEquiv_map [Algebra ℚ K] {θ' : K →ₐc[R] K} (f : H →ₐc[R] K)
    (hf : θ'.comp f = f.comp θ)
    (z : {z : WithConv (K →ₐ[R] R) × WithConv (K →ₐ[R] R) // IsQuasiUnipotentTamePair θ' q z}) :
    (tamePairEquiv θ q ⟨_, z.property.map hf⟩).val =
      ((BialgHom.mapDomain f (tamePairEquiv θ' q z).val.1.1,
        BialgHom.mapDomain f (tamePairEquiv θ' q z).val.1.2),
        derivationComp f (tamePairEquiv θ' q z).val.2) := by
  simp only [coe_tamePairEquiv_apply, mapDomain_finOrderPart z.property.isQuasiUnipotentPoint,
    derivationComp_monodromy z.property.isQuasiUnipotentPoint]

/-- An equivariant homomorphism of affine groups preserves Weil–Deligne triples. -/
theorem IsTameWeilDeligneTriple.map [Algebra ℚ K] {θ' : K →ₐc[R] K}
    {z : (WithConv (K →ₐ[R] R) × WithConv (K →ₐ[R] R)) × Derivation R K (CounitAlgebra R K R)}
    (hz : IsTameWeilDeligneTriple θ' q z) {f : H →ₐc[R] K} (hf : θ'.comp f = f.comp θ) :
    IsTameWeilDeligneTriple θ q
      ((BialgHom.mapDomain f z.1.1, BialgHom.mapDomain f z.1.2), derivationComp f z.2) := by
  have key := BialgHom.tamePairEquiv_map f hf ((tamePairEquiv θ' q).symm ⟨z, hz⟩)
  rw [Equiv.apply_symm_apply] at key
  exact key ▸ Subtype.property _

end Equiv

end TauCeti.HopfAlgebra
