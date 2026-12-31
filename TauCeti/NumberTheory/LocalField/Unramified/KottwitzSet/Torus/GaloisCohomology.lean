/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NewtonKernel
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# The Galois cohomology of a torus inside `B(T)`

Let `E` be a nonarchimedean local field, `E^{ur}` its maximal unramified extension, and `T` a torus
over `E`, which may be ramified. Every class of the Galois cohomology group `H¹(E, T)` is
unramified, that is, inflation

`H¹(Gal(E^{ur}/E), T(E^{ur})) → H¹(E, T)`

is an isomorphism (`TauCeti.TorusCommHopfAlgCat.unramifiedH1MulEquivGaloisH1`). Its inverse,
followed by the evaluation of a cocycle at the arithmetic Frobenius, is a homomorphism

`H¹(E, T) → B(T)`

to Kottwitz's group of `σ`-conjugacy classes. It is injective, and its image is the set of classes
with trivial Newton point, which is the torsion subgroup of `B(T)`.

## Main definitions

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `galoisH1ToKottwitzSet`: the homomorphism from `H¹(E, T)` to `B(T)`.
* `galoisH1MulEquivTorsion`: the isomorphism of `H¹(E, T)` with the torsion subgroup of `B(T)`.

## Main results

* `galoisH1ToKottwitzSet_infl`: the map to `B(T)` on an inflated class is the evaluation at the
  Frobenius.
* `galoisH1ToKottwitzSet_injective`: the map to `B(T)` is injective.
* `range_galoisH1ToKottwitzSet`: the image of the map to `B(T)` is the Newton kernel, and
  `range_galoisH1ToKottwitzSet_eq_torsion`: it is the torsion subgroup.
* `mapDomain_galoisH1ToKottwitzSet`: the map to `B(T)` is natural in `T`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§1–2.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §1.3.3.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §3.2.
-/

public section

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable (T : TorusCommHopfAlgCat.{u} E)

/-- **From the Galois cohomology of a torus to `B(T)`.** The homomorphism `H¹(E, T) → B(T)` sends
the inflation of the class of a cocycle `c` of `Gal(E^{ur}/E)` to the `σ`-conjugacy class of the
value of `c` at the arithmetic Frobenius. -/
noncomputable def galoisH1ToKottwitzSet : GaloisH1 E T.obj →* KottwitzSet E T.obj :=
  (nonabelianH1ToKottwitzSetHom E T.obj).comp T.unramifiedH1MulEquivGaloisH1.symm.toMonoidHom

/-- The map to `B(T)` is the inverse of the inflation isomorphism followed by the evaluation of a
cocycle at the arithmetic Frobenius. -/
theorem galoisH1ToKottwitzSet_apply (x : GaloisH1 E T.obj) :
    galoisH1ToKottwitzSet T x =
      nonabelianH1ToKottwitzSet E T.obj (T.unramifiedH1MulEquivGaloisH1.symm x) := by
  simp [galoisH1ToKottwitzSet]

/-- The map to `B(T)` on an inflated class, for any embedding of `E^{ur}` into the separable closure
of `E`. -/
@[simp]
theorem galoisH1ToKottwitzSet_infl (τ : Unramified E →ₐ[E] SeparableClosure E)
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E))) :
    galoisH1ToKottwitzSet T (GaloisPoints.infl T.obj τ x) =
      nonabelianH1ToKottwitzSet E T.obj x := by
  simp [galoisH1ToKottwitzSet_apply]

/-- **`H¹(E, T) → B(T)` is injective** for a torus `T`. -/
theorem galoisH1ToKottwitzSet_injective : Function.Injective (galoisH1ToKottwitzSet T) := by
  rw [funext (galoisH1ToKottwitzSet_apply T)]
  exact (nonabelianH1ToKottwitzSet_injective E T.obj).comp (MulEquiv.injective _)

/-- **The image of `H¹(E, T)` in `B(T)`** is the set of classes with trivial Newton morphism. See
Kottwitz, *B(G) for all local and global fields*, §1.3.3. -/
theorem range_galoisH1ToKottwitzSet :
    Set.range (galoisH1ToKottwitzSet T) = KottwitzSet.newtonKernel E T.obj := by
  rw [← range_nonabelianH1ToKottwitzSet, funext (galoisH1ToKottwitzSet_apply T)]
  exact T.unramifiedH1MulEquivGaloisH1.symm.surjective.range_comp _

/-- The image of `H¹(E, T)` in `B(T)` is the torsion subgroup. -/
theorem range_galoisH1ToKottwitzSet_eq_torsion :
    (galoisH1ToKottwitzSet T).range = CommGroup.torsion (KottwitzSet E T.obj) := by
  rw [← range_nonabelianH1ToKottwitzSetHom]
  exact MonoidHom.range_comp_of_surjective _ _ T.unramifiedH1MulEquivGaloisH1.symm.surjective

/-- **The Galois cohomology of a torus is the torsion of `B(T)`.** The isomorphism is the map
`galoisH1ToKottwitzSet`. -/
noncomputable def galoisH1MulEquivTorsion :
    GaloisH1 E T.obj ≃* CommGroup.torsion (KottwitzSet E T.obj) :=
  T.unramifiedH1MulEquivGaloisH1.symm.trans (nonabelianH1MulEquivTorsion E T.obj)

@[simp]
theorem coe_galoisH1MulEquivTorsion_apply (x : GaloisH1 E T.obj) :
    (galoisH1MulEquivTorsion T x : KottwitzSet E T.obj) = galoisH1ToKottwitzSet T x := by
  simp [galoisH1MulEquivTorsion, galoisH1ToKottwitzSet_apply]

@[simp]
theorem galoisH1ToKottwitzSet_galoisH1MulEquivTorsion_symm
    (x : CommGroup.torsion (KottwitzSet E T.obj)) :
    galoisH1ToKottwitzSet T ((galoisH1MulEquivTorsion T).symm x) = x := by
  rw [← coe_galoisH1MulEquivTorsion_apply, MulEquiv.apply_symm_apply]

/-- **Naturality in the torus.** A homomorphism `T' → T` of tori over `E`, given by a morphism `φ`
of coordinate rings, commutes with the maps from Galois cohomology to `B(T')` and `B(T)`. -/
theorem mapDomain_galoisH1ToKottwitzSet {T T' : TorusCommHopfAlgCat.{u} E}
    (φ : T.obj →ₐc[E] T'.obj) (x : GaloisH1 E T'.obj) :
    AlgHom.TwistedConjClasses.mapDomain _ φ (galoisH1ToKottwitzSet T' x) =
      galoisH1ToKottwitzSet T (GaloisH1.map φ x) := by
  obtain ⟨x, rfl⟩ := T'.unramifiedH1MulEquivGaloisH1.surjective x
  simp [TorusCommHopfAlgCat.map_unramifiedH1MulEquivGaloisH1, galoisH1ToKottwitzSet_apply,
    mapDomain_nonabelianH1ToKottwitzSet]

end TauCeti.MaxUnramifiedCompletion
