/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.GaloisDescent
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Lift
import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Homomorphisms from a diagonalizable group to a group split by a Galois extension

Let `L / k` be a Galois extension of fields, possibly of infinite degree, and let `H` be a
bialgebra over `k` whose scalar extension `L ⊗[k] H` is spanned by its group-like elements. For the
coordinate Hopf algebra of an affine group `T`, this says that `T` is of multiplicative type and
split by `L`, and the group-like elements of `L ⊗[k] H` are the characters `X(T)` of `T` over `L`,
with their action of `Gal(L / k)`.

A homomorphism `D(N) → T` over `k` from the diagonalizable group with character group `N` has a
coordinate map `F : H →ₐc[k] k[N]`, and induces a map of characters `X(T) → N` over `L`. Since the
Galois group acts trivially on the characters of `D(N)`, that map is Galois invariant. This file
proves that every Galois-invariant homomorphism `X(T) → N` arises from exactly one `F`. No
finiteness is assumed of `N`, of `X(T)` or of `L / k`. For homomorphisms between groups of
multiplicative type and finite type, in terms of characters over the algebraic closure, see
`TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.SeparableDescent`.

## Main declarations

* `BialgHom.splitCharacterMap L F`: the map `X(T) → N` of characters over `L` induced by `F`.
* `BialgHom.splitCharacterMap_smul`: it is Galois invariant.
* `BialgHom.splitCharacterMap_comp` and `BialgHom.splitCharacterMap_mapDomainBialgHom_comp`: it is
  functorial in `T` and in `N`.
* `BialgHom.splitCharacterMap_one` and `BialgHom.splitCharacterMap_convMul`: it sends the trivial
  homomorphism to the trivial map and, for commutative `T`, is multiplicative in `F`.
* `TauCeti.DiagonalizableGroup.homEquivGaloisInvariant`: homomorphisms `D(N) → T` over `k` are the
  Galois-invariant homomorphisms `X(T) → N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Appendix A.64.
-/

public section

open WithConv
open scoped TensorProduct

namespace BialgHom

section ConnectedBase

variable {k : Type*} (L : Type*) {H N : Type*} [CommSemiring k] [CommRing L]
  [ConnectedSpace (PrimeSpectrum L)] [Algebra k L] [Semiring H] [Bialgebra k H] [CommMonoid N]

/-- The map of characters over `L` induced by a homomorphism `D(N) → T` with coordinate map
`F : H →ₐc[k] k[N]`: the group-like elements of `L ⊗[k] H` are the characters of `T` over `L`, and
those of `L ⊗[k] k[N]` are the elements of `N`. -/
noncomputable def splitCharacterMap (F : H →ₐc[k] MonoidAlgebra k N) :
    GroupLike L (L ⊗[k] H) →* N :=
  (TauCeti.MonoidAlgebra.groupLikeEquiv L).toMonoidHom.comp
    ((MonoidAlgebra.scalarTensorBialgEquiv k L (G := N)).toBialgHom.comp
      (Bialgebra.TensorProduct.map (BialgHom.id L L) F)).mapGroupLike

variable {L}

/-- The character `χ` of `T` restricts to the character `n` of `D(N)` exactly when the scalar
extension of `F` sends the group-like element `χ` to `1 ⊗ [n]`. -/
theorem splitCharacterMap_apply_eq_iff {F : H →ₐc[k] MonoidAlgebra k N}
    {χ : GroupLike L (L ⊗[k] H)} {n : N} :
    F.splitCharacterMap L χ = n ↔
      Bialgebra.TensorProduct.map (BialgHom.id L L) F χ.val = 1 ⊗ₜ MonoidAlgebra.single n 1 := by
  rw [splitCharacterMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff, val_mapGroupLike, comp_apply,
    BialgEquiv.coe_toBialgHom, ← MonoidAlgebra.scalarTensorBialgEquiv_symm_single k L (G := N)]
  exact (MonoidAlgebra.scalarTensorBialgEquiv k L (G := N)).toEquiv.eq_symm_apply.symm

/-- The scalar extension of `F` sends a character `χ` of `T` to `1 ⊗ [n]`, with `n` its restriction
to `D(N)`. -/
theorem map_val_eq_tmul_splitCharacterMap (F : H →ₐc[k] MonoidAlgebra k N)
    (χ : GroupLike L (L ⊗[k] H)) :
    Bialgebra.TensorProduct.map (BialgHom.id L L) F χ.val =
      1 ⊗ₜ MonoidAlgebra.single (F.splitCharacterMap L χ) 1 :=
  splitCharacterMap_apply_eq_iff.mp rfl

/-- **The induced map of characters is Galois invariant**, because the Galois group acts trivially
on the characters of a diagonalizable group. -/
@[simp]
theorem splitCharacterMap_smul (F : H →ₐc[k] MonoidAlgebra k N) (σ : L ≃ₐ[k] L)
    (χ : GroupLike L (L ⊗[k] H)) :
    F.splitCharacterMap L (σ • χ) = F.splitCharacterMap L χ := by
  rw [splitCharacterMap_apply_eq_iff, ← val_mapGroupLike, mapGroupLike_baseChangeMap_smul,
    TauCeti.ScalarAut.val_smul, val_mapGroupLike, map_val_eq_tmul_splitCharacterMap,
    TauCeti.ScalarAut.smul_tmul, map_one]

/-- The map of characters induced by a composite `D(N) → T → T'` is the composite of the maps of
characters. -/
theorem splitCharacterMap_comp {H' : Type*} [Semiring H'] [Bialgebra k H']
    (F : H →ₐc[k] MonoidAlgebra k N) (g : H' →ₐc[k] H) :
    (F.comp g).splitCharacterMap L = (F.splitCharacterMap L).comp
      (Bialgebra.TensorProduct.map (BialgHom.id L L) g).mapGroupLike := by
  refine MonoidHom.ext fun χ ↦ splitCharacterMap_apply_eq_iff.mpr ?_
  rw [MonoidHom.comp_apply, ← map_val_eq_tmul_splitCharacterMap, val_mapGroupLike,
    TauCeti.Bialgebra.TensorProduct.map_id_comp, comp_apply]

/-- The map of characters induced by a composite `D(N') → D(N) → T`, whose first map is induced by
`φ : N → N'`, is the composite of the map of characters `X(T) → N` with `φ`. -/
@[simp]
theorem splitCharacterMap_mapDomainBialgHom_comp {N' : Type*} [CommMonoid N'] (φ : N →* N')
    (F : H →ₐc[k] MonoidAlgebra k N) :
    ((MonoidAlgebra.mapDomainBialgHom k φ).comp F).splitCharacterMap L =
      φ.comp (F.splitCharacterMap L) := by
  refine MonoidHom.ext fun χ ↦ splitCharacterMap_apply_eq_iff.mpr ?_
  rw [TauCeti.Bialgebra.TensorProduct.map_id_comp, comp_apply, map_val_eq_tmul_splitCharacterMap]
  simp

/-- The trivial homomorphism `D(N) → T` induces the trivial map of characters. The unit on the left
is that of the convolution product of coordinate maps. -/
@[simp]
theorem splitCharacterMap_one :
    (1 : WithConv (H →ₐc[k] MonoidAlgebra k N)).ofConv.splitCharacterMap L = 1 := by
  -- The trivial homomorphism is unchanged by composition with the trivial endomorphism of `D(N)`.
  have h : (MonoidAlgebra.mapDomainBialgHom k (1 : N →* N)).comp
      (1 : WithConv (H →ₐc[k] MonoidAlgebra k N)).ofConv =
        (1 : WithConv (H →ₐc[k] MonoidAlgebra k N)).ofConv := by
    ext x
    simp
  rw [← h, splitCharacterMap_mapDomainBialgHom_comp, MonoidHom.one_comp]

/-- The map of characters induced by a product of homomorphisms `D(N) → T` is the product of the
maps of characters. The product on the left is the convolution product of coordinate maps. -/
@[simp]
theorem splitCharacterMap_convMul [Coalgebra.IsCocomm k H]
    (F G : WithConv (H →ₐc[k] MonoidAlgebra k N)) :
    (F * G).ofConv.splitCharacterMap L =
      F.ofConv.splitCharacterMap L * G.ofConv.splitCharacterMap L := by
  have hmul : toConv ((F * G).ofConv : H →ₗ[k] MonoidAlgebra k N) =
      toConv (F.ofConv : H →ₗ[k] MonoidAlgebra k N) * toConv (G.ofConv : H →ₗ[k] _) :=
    toLinearMap_convMul F G
  refine MonoidHom.ext fun χ ↦ splitCharacterMap_apply_eq_iff.mpr ?_
  have h := χ.isGroupLikeElem_val.ofConv_convMul_apply
    (toConv ((F.ofConv : H →ₗ[k] MonoidAlgebra k N).baseChange L))
    (toConv ((G.ofConv : H →ₗ[k] MonoidAlgebra k N).baseChange L))
  rw [← LinearMap.toConv_baseChange_convMul L (toConv (F.ofConv : H →ₗ[k] MonoidAlgebra k N))
    (toConv (G.ofConv : H →ₗ[k] MonoidAlgebra k N)), ← hmul] at h
  simpa [← TauCeti.Bialgebra.TensorProduct.coe_map_id, map_val_eq_tmul_splitCharacterMap] using h

/-- If `L ⊗[k] H` is spanned by its group-like elements, then `F` is determined by the map it
induces on characters over `L`. -/
theorem splitCharacterMap_injective [FaithfulSMul k L]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤) :
    Function.Injective (splitCharacterMap L : (H →ₐc[k] MonoidAlgebra k N) → _) := by
  intro F G h
  have hmap : (Bialgebra.TensorProduct.map (BialgHom.id L L) F :
      L ⊗[k] H →ₗ[L] L ⊗[k] MonoidAlgebra k N) =
        (Bialgebra.TensorProduct.map (BialgHom.id L L) G :
          L ⊗[k] H →ₗ[L] L ⊗[k] MonoidAlgebra k N) :=
    LinearMap.ext_on_range hspan fun χ ↦ by
      rw [coe_toLinearMap, coe_toLinearMap, map_val_eq_tmul_splitCharacterMap, h,
        map_val_eq_tmul_splitCharacterMap]
  refine BialgHom.ext fun x ↦
    Algebra.TensorProduct.includeRight_injective (A := L) (FaithfulSMul.algebraMap_injective k L) ?_
  simpa using LinearMap.congr_fun hmap (1 ⊗ₜ x)

end ConnectedBase

section Field

variable {k L H N : Type*} [Field k] [Field L] [Algebra k L] [Semiring H] [Bialgebra k H]
  [CommMonoid N]

/-- Let `L / k` be Galois and let `L ⊗[k] H` be spanned by its group-like elements. Then every
Galois-invariant homomorphism from these to `N` is induced by a morphism `H → k[N]`. -/
theorem exists_splitCharacterMap_eq [IsGalois k L]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (φ : GroupLike L (L ⊗[k] H) →* N) (hφ : ∀ (σ : L ≃ₐ[k] L) χ, φ (σ • χ) = φ χ) :
    ∃ F : H →ₐc[k] MonoidAlgebra k N, F.splitCharacterMap L = φ := by
  -- Extend `φ` linearly over `L`, then descend the extension along `L / k`.
  let e := MonoidAlgebra.scalarTensorBialgEquiv k L (G := N)
  let f : GroupLike L (L ⊗[k] H) →* GroupLike L (L ⊗[k] MonoidAlgebra k N) :=
    e.symm.toBialgHom.mapGroupLike.comp ((TauCeti.MonoidAlgebra.groupLikeOf L N).comp φ)
  have hf (χ) : (f χ).val = 1 ⊗ₜ MonoidAlgebra.single (φ χ) 1 := by
    simp [f, e]
  let G := f.liftBialgHom linearIndep_groupLikeVal hspan
  have hG (χ) : G.mapGroupLike χ = f χ :=
    DFunLike.congr_fun (f.mapGroupLike_liftBialgHom linearIndep_groupLikeVal hspan) χ
  have hequiv (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
      G (TensorProduct.map σ.toLinearMap LinearMap.id x) =
        TensorProduct.map σ.toLinearMap LinearMap.id (G x) := by
    rw [TauCeti.ScalarAut.tensorProductMap_eq_smul, TauCeti.ScalarAut.tensorProductMap_eq_smul]
    refine (G.map_smul_iff_groupLike hspan σ).mpr (fun χ ↦ GroupLike.val_injective ?_) x
    rw [hG, hG, TauCeti.ScalarAut.val_smul, hf, hf, hφ, TauCeti.ScalarAut.smul_tmul, map_one]
  refine ⟨G.galoisDescend hequiv, MonoidHom.ext fun χ ↦ ?_⟩
  rw [splitCharacterMap_apply_eq_iff, map_galoisDescend, ← val_mapGroupLike, hG, hf]

end Field

end BialgHom

namespace TauCeti.DiagonalizableGroup

variable {k L H : Type*} (N : Type*) [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [Semiring H] [Bialgebra k H] [CommMonoid N]

/-- **Homomorphisms from a diagonalizable group to a group split by a Galois extension.** Let
`L / k` be Galois and let `L ⊗[k] H` be spanned by its group-like elements, so that `H` is the
coordinate ring of a group `T` of multiplicative type split by `L`. The homomorphisms `D(N) → T`
over `k` are the Galois-invariant homomorphisms from the characters of `T` over `L` to `N`. -/
noncomputable def homEquivGaloisInvariant
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤) :
    (H →ₐc[k] MonoidAlgebra k N) ≃
      {φ : GroupLike L (L ⊗[k] H) →* N // ∀ (σ : L ≃ₐ[k] L) χ, φ (σ • χ) = φ χ} :=
  Equiv.ofBijective (fun F ↦ ⟨F.splitCharacterMap L, F.splitCharacterMap_smul⟩)
    ⟨fun _ _ h ↦ BialgHom.splitCharacterMap_injective hspan (congrArg Subtype.val h), fun φ ↦
      (BialgHom.exists_splitCharacterMap_eq hspan φ.val φ.property).imp fun _ ↦ Subtype.ext⟩

variable {N}

/-- The homomorphism of character groups corresponding to `F` is the induced map of characters
over `L`. -/
@[simp]
theorem coe_homEquivGaloisInvariant_apply
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (F : H →ₐc[k] MonoidAlgebra k N) :
    (homEquivGaloisInvariant N hspan F).val = F.splitCharacterMap L :=
  (rfl)

/-- The homomorphism `D(N) → T` corresponding to `φ` induces `φ` on characters over `L`. -/
@[simp]
theorem splitCharacterMap_homEquivGaloisInvariant_symm
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (φ : {φ : GroupLike L (L ⊗[k] H) →* N // ∀ (σ : L ≃ₐ[k] L) χ, φ (σ • χ) = φ χ}) :
    ((homEquivGaloisInvariant N hspan).symm φ).splitCharacterMap L = φ.val := by
  rw [← coe_homEquivGaloisInvariant_apply hspan, Equiv.apply_symm_apply]

end TauCeti.DiagonalizableGroup
